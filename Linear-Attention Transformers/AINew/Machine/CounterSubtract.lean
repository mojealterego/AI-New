import AINew.Machine.CounterBigStep
import AINew.Machine.CounterCompositionLoop

/-!
# Saturating subtraction on counter registers

The machine computes max(left-right, 0) in the left register. It consumes
right while decrementing left in lockstep. Both input registers are mutable;
the nonnegative residual of right is retained in the second register.
No primitive subtraction instruction is used.
-/

namespace AINew.Machine.CounterSubtract

open AINew.Machine.Counter
open AINew.Machine.CounterCompositionLoop

/-- Exact number of transitions until the subtraction controller halts. -/
def subtractFuel (left right : Nat) : Nat :=
  if right ≤ left then 2 * right + 1 else 2 * left + 2

/-- The arithmetic result in the first register. -/
def subtractResult (left right : Nat) : Nat :=
  left - right

/-- Residual second register after the deliberate final unmatched right decrement. -/
def subtractRightResidual (left right : Nat) : Nat :=
  right - (left + 1)

/-- The exact fuel recurrence when both operands are positive. -/
theorem subtractFuel_succ_succ (left right : Nat) :
    subtractFuel (left + 1) (right + 1) =
      subtractFuel left right + 2 := by
  by_cases h : right ≤ left
  · have h' : right + 1 ≤ left + 1 := by omega
    simp [subtractFuel, h, h']
    omega
  · have h' : ¬ right + 1 ≤ left + 1 := by omega
    simp [subtractFuel, h, h']
    omega

/-- Six labels are not needed: two loop labels and one terminal label suffice. -/
def subtractMachine : CounterMachine (Fin 2) (Fin 3) where
  start := 0
  instruction := fun label =>
    if label = 0 then .zeroOrDecrement 1 2 1
    else if label = 1 then .zeroOrDecrement 0 2 0
    else .halt

/-- Canonical state: R0 is the minuend, R1 the subtrahend. -/
def subtractState (label : Fin 3)
    (left right output : Nat) : Configuration (Fin 2) (Fin 3) where
  label := label
  counters := fun counter => if counter = 0 then left else right
  output := output

/-- A positive right operand is decremented before the left test. -/
theorem subtract_right_positive (left right output : Nat) :
    step subtractMachine
      (subtractState 0 left (right + 1) output) =
    some (subtractState 1 left right output) := by
  simp [step, subtractMachine, subtractState]

/-- A positive left operand is decremented after the right decrement. -/
theorem subtract_left_positive (left right output : Nat) :
    step subtractMachine
      (subtractState 1 (left + 1) right output) =
    some (subtractState 0 left right output) := by
  simp [step, subtractMachine, subtractState]

/-- A zero right operand terminates and preserves the remaining left value. -/
theorem subtract_right_zero (left output : Nat) :
    step subtractMachine (subtractState 0 left 0 output) =
    some (subtractState 2 left 0 output) := by
  simp [step, subtractMachine, subtractState]

/-- A zero left operand terminates after the unmatched right decrement. -/
theorem subtract_left_zero (right output : Nat) :
    step subtractMachine (subtractState 1 0 right output) =
    some (subtractState 2 0 right output) := by
  simp [step, subtractMachine, subtractState]

/--
Exact finite trace for saturating subtraction. On termination, R0 is
max(left-right,0), and R1 contains max(right-left-1,0).
-/
theorem subtract_steps :
    ∀ left right output,
      Steps subtractMachine (subtractFuel left right)
        (subtractState 0 left right output)
        (subtractState 2 (subtractResult left right)
          (subtractRightResidual left right) output) := by
  intro left
  induction left with
  | zero =>
      intro right output
      cases right with
      | zero =>
          have hStep := subtract_right_zero 0 output
          have hFuel : subtractFuel 0 0 = 1 := by simp [subtractFuel]
          simpa [hFuel, subtractResult, subtractRightResidual] using
            (Steps.tail hStep (Steps.refl (subtractState 2 0 0 output)))
      | succ right =>
          have hFirst := subtract_right_positive 0 right output
          have hSecond := subtract_left_zero right output
          have hTrace := Steps.tail hFirst (Steps.tail hSecond (Steps.refl _))
          have hFuel : subtractFuel 0 (right + 1) = 2 := by
            simp [subtractFuel]
          simpa [hFuel, subtractResult, subtractRightResidual] using hTrace
  | succ left ih =>
      intro right output
      cases right with
      | zero =>
          have hStep := subtract_right_zero (left + 1) output
          have hFuel : subtractFuel (left + 1) 0 = 1 := by
            simp [subtractFuel]
          simpa [hFuel, subtractResult, subtractRightResidual] using
            (Steps.tail hStep (Steps.refl _))
      | succ right =>
          have hFirst := subtract_right_positive (left + 1) right output
          have hSecond := subtract_left_positive left right output
          have hRest := ih right output
          have hTrace := Steps.tail hFirst (Steps.tail hSecond hRest)
          have hFuel := subtractFuel_succ_succ left right
          have hLeft :
              subtractResult (left + 1) (right + 1) =
                subtractResult left right := by
            dsimp [subtractResult]
            omega
          have hRight :
              subtractRightResidual (left + 1) (right + 1) =
                subtractRightResidual left right := by
            dsimp [subtractRightResidual]
            omega
          simpa [hFuel, hLeft, hRight, Nat.add_assoc] using hTrace

/-- The bounded evaluator halts at the exact subtraction budget. -/
theorem runFuel_subtract_exact (left right output : Nat) :
    runFuel subtractMachine (subtractFuel left right)
      (subtractState 0 left right output) =
    .halted (subtractState 2 (left - right)
      (right - (left + 1)) output) := by
  rw [runFuel_of_steps subtractMachine
    (subtractFuel left right)
    (subtractState 0 left right output)
    (subtractState 2 (left - right) (right - (left + 1)) output)
    (subtract_steps left right output)]
  simp [runFuel, subtractMachine, subtractState]

/-- The saturating difference is defined in register-valued partial semantics. -/
theorem subtract_part_correct (left right output : Nat) :
    left - right ∈
      runUntilHaltRegister subtractMachine
        (subtractState 0 left right output) 0 := by
  apply (runUntilHaltRegister_mem_iff_RegisterBigStep
    subtractMachine (subtractState 0 left right output) 0 (left - right)).2
  have hRun := runFuel_subtract_exact left right output
  have hBig := runFuel_halted_to_RegisterBigStep subtractMachine 0
    (subtractFuel left right)
    (subtractState 0 left right output)
    (subtractState 2 (left - right) (right - (left + 1)) output) hRun
  simpa [subtractState] using hBig

end AINew.Machine.CounterSubtract
