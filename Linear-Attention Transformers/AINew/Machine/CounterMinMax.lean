import AINew.Machine.CounterBigStep
import AINew.Machine.CounterCompositionLoop

/-!
# Simultaneous minimum and maximum on counter registers

The machine destructively consumes both input counters and computes min and
max into two result counters. It uses no comparison or min/max instruction:
paired decrements count the common part into both outputs, then a residual
loop adds the remaining larger operand to the maximum output.
-/

namespace AINew.Machine.CounterMinMax

open AINew.Machine.Counter
open AINew.Machine.CounterCompositionLoop

/-- Minimum defined by a decidable natural-number comparison. -/
def counterMin (left right : Nat) : Nat :=
  if left ≤ right then left else right

/-- Maximum defined by a decidable natural-number comparison. -/
def counterMax (left right : Nat) : Nat :=
  if left ≤ right then right else left

/-- The compiler-facing minimum agrees exactly with Mathlib's Nat.min. -/
theorem counterMin_eq_nat_min (left right : Nat) :
    counterMin left right = Nat.min left right := by
  by_cases h : left ≤ right
  · simp [counterMin, h, Nat.min_eq_left h]
  · have h' : right ≤ left := by omega
    simp [counterMin, h, Nat.min_eq_right h']

/-- The compiler-facing maximum agrees exactly with Mathlib's Nat.max. -/
theorem counterMax_eq_nat_max (left right : Nat) :
    counterMax left right = Nat.max left right := by
  by_cases h : left ≤ right
  · simp [counterMax, h, Nat.max_eq_right h]
  · have h' : right ≤ left := by omega
    simp [counterMax, h, Nat.max_eq_left h']

/-- Incrementing both operands increments their minimum. -/
theorem counterMin_succ_succ (left right : Nat) :
    counterMin (left + 1) (right + 1) = counterMin left right + 1 := by
  by_cases h : left ≤ right
  · have h' : left + 1 ≤ right + 1 := by omega
    simp [counterMin, h, h']
  · have h' : ¬ left + 1 ≤ right + 1 := by omega
    simp [counterMin, h, h']

/-- Incrementing both operands increments their maximum. -/
theorem counterMax_succ_succ (left right : Nat) :
    counterMax (left + 1) (right + 1) = counterMax left right + 1 := by
  by_cases h : left ≤ right
  · have h' : left + 1 ≤ right + 1 := by omega
    simp [counterMax, h, h']
  · have h' : ¬ left + 1 ≤ right + 1 := by omega
    simp [counterMax, h, h']

/-- Eight controller states plus the terminal state compute both extrema. -/
def minMaxMachine : CounterMachine (Fin 4) (Fin 9) where
  start := 0
  instruction := fun label =>
    if label = 0 then .zeroOrDecrement 0 4 1
    else if label = 1 then .zeroOrDecrement 1 6 2
    else if label = 2 then .increment 2 3
    else if label = 3 then .increment 3 0
    else if label = 4 then .zeroOrDecrement 1 8 5
    else if label = 5 then .increment 3 4
    else if label = 6 then .increment 3 7
    else if label = 7 then .zeroOrDecrement 0 8 6
    else .halt

/--
Canonical state:
R0 = remaining left input, R1 = remaining right input,
R2 = minimum accumulator, R3 = maximum accumulator.
-/
def minMaxState (label : Fin 9)
    (left right minimum maximum output : Nat) :
    Configuration (Fin 4) (Fin 9) where
  label := label
  counters := fun counter =>
    if counter = 0 then left
    else if counter = 1 then right
    else if counter = 2 then minimum
    else maximum
  output := output

/-- Positive left input is consumed and the right test follows. -/
theorem minMax_left_positive
    (left right minimum maximum output : Nat) :
    step minMaxMachine
      (minMaxState 0 (left + 1) right minimum maximum output) =
    some (minMaxState 1 left right minimum maximum output) := by
  simp [step, minMaxMachine, minMaxState]

/-- Positive right input is consumed after the left unit. -/
theorem minMax_right_positive
    (left right minimum maximum output : Nat) :
    step minMaxMachine
      (minMaxState 1 left (right + 1) minimum maximum output) =
    some (minMaxState 2 left right minimum maximum output) := by
  simp [step, minMaxMachine, minMaxState]

/-- One paired unit contributes to the minimum accumulator. -/
theorem minMax_increment_minimum
    (left right minimum maximum output : Nat) :
    step minMaxMachine
      (minMaxState 2 left right minimum maximum output) =
    some (minMaxState 3 left right (minimum + 1) maximum output) := by
  simp [step, minMaxMachine, minMaxState]

/-- One paired unit contributes to the maximum accumulator. -/
theorem minMax_increment_maximum
    (left right minimum maximum output : Nat) :
    step minMaxMachine
      (minMaxState 3 left right minimum maximum output) =
    some (minMaxState 0 left right minimum (maximum + 1) output) := by
  simp [step, minMaxMachine, minMaxState]

/-- Exhausted left input enters the right residual loop. -/
theorem minMax_left_zero
    (right minimum maximum output : Nat) :
    step minMaxMachine
      (minMaxState 0 0 right minimum maximum output) =
    some (minMaxState 4 0 right minimum maximum output) := by
  simp [step, minMaxMachine, minMaxState]

/-- Positive right residual is consumed. -/
theorem minMax_right_residual_positive
    (right minimum maximum output : Nat) :
    step minMaxMachine
      (minMaxState 4 0 (right + 1) minimum maximum output) =
    some (minMaxState 5 0 right minimum maximum output) := by
  simp [step, minMaxMachine, minMaxState]

/-- Each unit in the right residual increments only the maximum. -/
theorem minMax_increment_right_residual
    (right minimum maximum output : Nat) :
    step minMaxMachine
      (minMaxState 5 0 right minimum maximum output) =
    some (minMaxState 4 0 right minimum (maximum + 1) output) := by
  simp [step, minMaxMachine, minMaxState]

/-- Exhausted right input enters the left residual controller. -/
theorem minMax_right_zero
    (left minimum maximum output : Nat) :
    step minMaxMachine
      (minMaxState 1 left 0 minimum maximum output) =
    some (minMaxState 6 left 0 minimum maximum output) := by
  simp [step, minMaxMachine, minMaxState]

/-- The first unmatched left unit increments the maximum. -/
theorem minMax_increment_left_residual
    (left minimum maximum output : Nat) :
    step minMaxMachine
      (minMaxState 6 left 0 minimum maximum output) =
    some (minMaxState 7 left 0 minimum (maximum + 1) output) := by
  simp [step, minMaxMachine, minMaxState]

/-- Positive left residual is consumed and returns to the max increment. -/
theorem minMax_left_residual_positive
    (left minimum maximum output : Nat) :
    step minMaxMachine
      (minMaxState 7 (left + 1) 0 minimum maximum output) =
    some (minMaxState 6 left 0 minimum maximum output) := by
  simp [step, minMaxMachine, minMaxState]

/-- The right residual loop consumes n units and adds n to maximum. -/
theorem minMax_drain_right_steps
    (n minimum maximum output : Nat) :
    Steps minMaxMachine (2 * n + 1)
      (minMaxState 4 0 n minimum maximum output)
      (minMaxState 8 0 0 minimum (maximum + n) output) := by
  induction n generalizing maximum with
  | zero =>
      exact Steps.tail (by
        simp [step, minMaxMachine, minMaxState]) (Steps.refl _)
  | succ n ih =>
      have hFirst := minMax_right_residual_positive n minimum maximum output
      have hSecond := minMax_increment_right_residual n minimum maximum output
      have hRest := ih (maximum + 1)
      have hTrace := Steps.tail hFirst (Steps.tail hSecond hRest)
      have hFuel : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
      have hMaximum : (maximum + 1) + n = maximum + (n + 1) := by omega
      simpa [hFuel, hMaximum, Nat.add_assoc] using hTrace

/-- The left residual loop adds its first consumed unit and every remaining unit to maximum. -/
theorem minMax_drain_left_steps
    (n minimum maximum output : Nat) :
    Steps minMaxMachine (2 * (n + 1))
      (minMaxState 6 n 0 minimum maximum output)
      (minMaxState 8 0 0 minimum (maximum + (n + 1)) output) := by
  induction n generalizing maximum with
  | zero =>
      have hFirst := minMax_increment_left_residual 0 minimum maximum output
      have hSecond : step minMaxMachine
          (minMaxState 7 0 0 minimum (maximum + 1) output) =
          some (minMaxState 8 0 0 minimum (maximum + 1) output) := by
        simp [step, minMaxMachine, minMaxState]
      simpa using Steps.tail hFirst (Steps.tail hSecond (Steps.refl _))
  | succ n ih =>
      have hFirst := minMax_increment_left_residual (n + 1) minimum maximum output
      have hSecond := minMax_left_residual_positive n minimum (maximum + 1) output
      have hRest := ih (maximum + 1)
      have hTrace := Steps.tail hFirst (Steps.tail hSecond hRest)
      have hFuel : 2 * ((n + 1) + 1) = 2 * (n + 1) + 2 := by omega
      have hMaximum : (maximum + 1) + (n + 1 + 1) =
          maximum + ((n + 1) + 1) := by omega
      simpa [hFuel, hMaximum, Nat.add_assoc] using hTrace

/--
For arbitrary initial accumulators, the machine adds Nat.min and Nat.max
to their respective outputs and consumes both input registers.
-/
theorem minMax_steps :
    ∀ total left right minimum maximum output,
      left + right = total →
      Steps minMaxMachine (2 * total + 2)
        (minMaxState 0 left right minimum maximum output)
        (minMaxState 8 0 0
          (minimum + counterMin left right)
          (maximum + counterMax left right) output) := by
  intro total
  induction total using Nat.strong_induction_on with
  | h total ih =>
      intro left right minimum maximum output hTotal
      cases left with
      | zero =>
          have hRight : right = total := by omega
          subst right
          have hFirst := minMax_left_zero total minimum maximum output
          have hRest := minMax_drain_right_steps total minimum maximum output
          have hTrace := Steps.tail hFirst hRest
          have hFuel : 2 * total + 2 = (2 * total + 1) + 1 := by omega
          have hMinimum : counterMin 0 total = 0 := by simp [counterMin]
          have hMaximum : counterMax 0 total = total := by simp [counterMax]
          simpa [hFuel, hMinimum, hMaximum, Nat.add_assoc] using hTrace
      | succ left =>
          cases right with
          | zero =>
              have hFirst := minMax_left_positive left 0 minimum maximum output
              have hSecond := minMax_right_zero left minimum maximum output
              have hRest := minMax_drain_left_steps left minimum maximum output
              have hTrace := Steps.tail hFirst (Steps.tail hSecond hRest)
              have hFuel : 2 * ((left + 1) + 0) + 2 =
                  2 + 2 * (left + 1) := by omega
              have hMinimum : counterMin (left + 1) 0 = 0 := by
                simp [counterMin]
              have hMaximum : counterMax (left + 1) 0 = left + 1 := by
                simp [counterMax]
              simpa [hFuel, hMinimum, hMaximum, Nat.add_assoc] using hTrace
          | succ right =>
              have hFirst := minMax_left_positive left (right + 1)
                minimum maximum output
              have hSecond := minMax_right_positive left (right + 1)
                minimum maximum output
              have hThird := minMax_increment_minimum left right
                minimum maximum output
              have hFourth := minMax_increment_maximum left right
                (minimum + 1) maximum output
              have hSmaller : left + right < total := by omega
              have hRest := ih (left + right) hSmaller
                left right (minimum + 1) (maximum + 1) output rfl
              have hTrace := Steps.tail hFirst
                (Steps.tail hSecond (Steps.tail hThird (Steps.tail hFourth hRest)))
              have hFuel : 2 * total + 2 =
                  4 + (2 * (left + right) + 2) := by omega
              have hMinimum : counterMin (left + 1) (right + 1) =
                  counterMin left right + 1 :=
                counterMin_succ_succ left right
              have hMaximum : counterMax (left + 1) (right + 1) =
                  counterMax left right + 1 :=
                counterMax_succ_succ left right
              have hMinimumAcc :
                  minimum + counterMin (left + 1) (right + 1) =
                    (minimum + 1) + counterMin left right := by
                rw [hMinimum]
                omega
              have hMaximumAcc :
                  maximum + counterMax (left + 1) (right + 1) =
                    (maximum + 1) + counterMax left right := by
                rw [hMaximum]
                omega
              simpa [hFuel, hMinimumAcc, hMaximumAcc, Nat.add_assoc] using hTrace

/-- Bounded evaluation halts after exactly 2*(left+right)+2 transitions. -/
theorem runFuel_minMax_exact
    (left right minimum maximum output : Nat) :
    runFuel minMaxMachine (2 * (left + right) + 2)
      (minMaxState 0 left right minimum maximum output) =
    .halted (minMaxState 8 0 0
      (minimum + counterMin left right)
      (maximum + counterMax left right) output) := by
  rw [runFuel_of_steps minMaxMachine
    (2 * (left + right) + 2)
    (minMaxState 0 left right minimum maximum output)
    (minMaxState 8 0 0
      (minimum + counterMin left right)
      (maximum + counterMax left right) output)
    (minMax_steps (left + right) left right minimum maximum output rfl)]
  simp [runFuel, minMaxMachine, minMaxState]

/-- Minimum is a defined register-valued result of the min/max machine. -/
theorem minMax_part_correct_min
    (left right output : Nat) :
    counterMin left right ∈
      runUntilHaltRegister minMaxMachine
        (minMaxState 0 left right 0 0 output) 2 := by
  apply (runUntilHaltRegister_mem_iff_RegisterBigStep
    minMaxMachine (minMaxState 0 left right 0 0 output)
    2 (counterMin left right)).2
  have hRun := runFuel_minMax_exact left right 0 0 output
  have hBig := runFuel_halted_to_RegisterBigStep minMaxMachine 2
    (2 * (left + right) + 2)
    (minMaxState 0 left right 0 0 output)
    (minMaxState 8 0 0 (counterMin left right) (counterMax left right) output)
    hRun
  simpa [minMaxState] using hBig

/-- Maximum is a defined register-valued result of the min/max machine. -/
theorem minMax_part_correct_max
    (left right output : Nat) :
    counterMax left right ∈
      runUntilHaltRegister minMaxMachine
        (minMaxState 0 left right 0 0 output) 3 := by
  apply (runUntilHaltRegister_mem_iff_RegisterBigStep
    minMaxMachine (minMaxState 0 left right 0 0 output)
    3 (counterMax left right)).2
  have hRun := runFuel_minMax_exact left right 0 0 output
  have hBig := runFuel_halted_to_RegisterBigStep minMaxMachine 3
    (2 * (left + right) + 2)
    (minMaxState 0 left right 0 0 output)
    (minMaxState 8 0 0 (counterMin left right) (counterMax left right) output)
    hRun
  simpa [minMaxState] using hBig

end AINew.Machine.CounterMinMax
