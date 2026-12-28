import AINew.Machine.CounterBigStep
import AINew.Machine.CounterCompositionLoop

/-!
# Source-preserving natural-number comparison

The machine compares two counters without destroying either input. It uses
two scratch counters to remember paired decrements, then restores both input
counters. The result code is stored in a dedicated register:
0 = less-than, 1 = equal, 2 = greater-than.
A sixth, permanently-zero register provides unconditional controller jumps.
-/

namespace AINew.Machine.CounterCompare

open AINew.Machine.Counter
open AINew.Machine.CounterCompositionLoop

/-- Result code for the strict total order on natural numbers. -/
def compareCode (left right : Nat) : Nat :=
  if left < right then 0 else if right < left then 2 else 1

/-- Exact execution cost, including arbitrary initial scratch contents. -/
def compareFuel (left right scratchLeft scratchRight : Nat) : Nat :=
  if left < right then
    8 * left + 8 + 2 * scratchLeft + 2 * scratchRight
  else if right < left then
    8 * right + 9 + 2 * scratchLeft + 2 * scratchRight
  else
    8 * left + 5 + 2 * scratchLeft + 2 * scratchRight

/-- The comparison result is invariant when both operands are incremented. -/
theorem compareCode_succ_succ (left right : Nat) :
    compareCode (left + 1) (right + 1) = compareCode left right := by
  by_cases hLeft : left < right
  · have hSucc : left + 1 < right + 1 := by omega
    simp [compareCode, hLeft, hSucc]
  · by_cases hRight : right < left
    · have hSucc : right + 1 < left + 1 := by omega
      simp [compareCode, hLeft, hRight, hSucc]
    · have hEqual : left = right := by omega
      subst right
      simp [compareCode]

/-- Result code zero is equivalent to strict less-than. -/
theorem compareCode_eq_zero_iff (left right : Nat) :
    compareCode left right = 0 ↔ left < right := by
  by_cases hLeft : left < right
  · simp [compareCode, hLeft] <;> omega
  · by_cases hRight : right < left
    · simp [compareCode, hLeft, hRight] <;> omega
    · have hEqual : left = right := by omega
      subst right
      simp [compareCode]

/-- Result code one is equivalent to equality. -/
theorem compareCode_eq_one_iff (left right : Nat) :
    compareCode left right = 1 ↔ left = right := by
  by_cases hLeft : left < right
  · simp [compareCode, hLeft] <;> omega
  · by_cases hRight : right < left
    · simp [compareCode, hLeft, hRight] <;> omega
    · have hEqual : left = right := by omega
      subst right
      simp [compareCode]

/-- Result code two is equivalent to strict greater-than. -/
theorem compareCode_eq_two_iff (left right : Nat) :
    compareCode left right = 2 ↔ right < left := by
  by_cases hLeft : left < right
  · simp [compareCode, hLeft] <;> omega
  · by_cases hRight : right < left
    · simp [compareCode, hLeft, hRight] <;> omega
    · have hEqual : left = right := by omega
      subst right
      simp [compareCode]

/-- Every paired decrement/restore iteration has a four-step prefix. -/
theorem compareFuel_succ_succ
    (left right scratchLeft scratchRight : Nat) :
    compareFuel (left + 1) (right + 1) scratchLeft scratchRight =
      4 + compareFuel left right (scratchLeft + 1) (scratchRight + 1) := by
  by_cases hLeft : left < right
  · have hSucc : left + 1 < right + 1 := by omega
    simp [compareFuel, hLeft, hSucc]
    omega
  · by_cases hRight : right < left
    · have hSucc : right + 1 < left + 1 := by omega
      simp [compareFuel, hLeft, hRight, hSucc]
      omega
    · have hEqual : left = right := by omega
      subst right
      simp [compareFuel]
      omega

/-- Six-register controller implementing source-preserving comparison. -/
def compareMachine : CounterMachine (Fin 6) (Fin 15) where
  start := 0
  instruction := fun label =>
    if label = 0 then .zeroOrDecrement 0 4 1
    else if label = 1 then .increment 2 2
    else if label = 2 then .zeroOrDecrement 1 8 3
    else if label = 3 then .increment 3 0
    else if label = 4 then .zeroOrDecrement 1 6 5
    else if label = 5 then .increment 3 7
    else if label = 6 then .increment 4 10
    else if label = 7 then .zeroOrDecrement 5 10 10
    else if label = 8 then .increment 4 9
    else if label = 9 then .increment 4 10
    else if label = 10 then .zeroOrDecrement 3 12 11
    else if label = 11 then .increment 1 10
    else if label = 12 then .zeroOrDecrement 2 14 13
    else if label = 13 then .increment 0 12
    else .halt

/--
Canonical comparison configuration:
0 left, 1 right, 2 left scratch, 3 right scratch,
4 result code, 5 zero sentinel.
-/
def compareState (label : Fin 15)
    (left right scratchLeft scratchRight result output : Nat) :
    Configuration (Fin 6) (Fin 15) where
  label := label
  counters := fun counter =>
    if counter = 0 then left
    else if counter = 1 then right
    else if counter = 2 then scratchLeft
    else if counter = 3 then scratchRight
    else if counter = 4 then result
    else 0
  output := output

/-- Consume one positive left unit. -/
theorem compare_left_positive
    (left right scratchLeft scratchRight output : Nat) :
    step compareMachine
      (compareState 0 (left + 1) right scratchLeft scratchRight 0 output) =
    some (compareState 1 left right scratchLeft scratchRight 0 output) := by
  simp [step, compareMachine, compareState]

/-- Save the consumed left unit. -/
theorem compare_increment_left_scratch
    (left right scratchLeft scratchRight output : Nat) :
    step compareMachine
      (compareState 1 left right scratchLeft scratchRight 0 output) =
    some (compareState 2 left right (scratchLeft + 1) scratchRight 0 output) := by
  simp [step, compareMachine, compareState]

/-- Consume one positive right unit. -/
theorem compare_right_positive
    (left right scratchLeft scratchRight output : Nat) :
    step compareMachine
      (compareState 2 left (right + 1) scratchLeft scratchRight 0 output) =
    some (compareState 3 left right scratchLeft scratchRight 0 output) := by
  simp [step, compareMachine, compareState]

/-- Save the consumed right unit and return to the left test. -/
theorem compare_increment_right_scratch
    (left right scratchLeft scratchRight output : Nat) :
    step compareMachine
      (compareState 3 left right scratchLeft scratchRight 0 output) =
    some (compareState 0 left right scratchLeft (scratchRight + 1) 0 output) := by
  simp [step, compareMachine, compareState]

/-- Zero left enters the final right-side test. -/
theorem compare_left_zero
    (right scratchLeft scratchRight output : Nat) :
    step compareMachine
      (compareState 0 0 right scratchLeft scratchRight 0 output) =
    some (compareState 4 0 right scratchLeft scratchRight 0 output) := by
  simp [step, compareMachine, compareState]

/-- Positive right after left exhaustion is consumed to distinguish LT. -/
theorem compare_right_after_left_positive
    (right scratchLeft scratchRight output : Nat) :
    step compareMachine
      (compareState 4 (0) (right + 1) scratchLeft scratchRight 0 output) =
    some (compareState 5 0 right scratchLeft scratchRight 0 output) := by
  simp [step, compareMachine, compareState]

/-- Record the extra right unit in scratch. -/
theorem compare_record_left_less
    (right scratchLeft scratchRight output : Nat) :
    step compareMachine
      (compareState 5 0 right scratchLeft scratchRight 0 output) =
    some (compareState 7 0 right scratchLeft (scratchRight + 1) 0 output) := by
  simp [step, compareMachine, compareState]

/-- The zero sentinel makes the LT branch's controller jump without changing data. -/
theorem compare_jump_left_less
    (left right scratchLeft scratchRight output : Nat) :
    step compareMachine
      (compareState 7 left right scratchLeft scratchRight 0 output) =
    some (compareState 10 left right scratchLeft scratchRight 0 output) := by
  simp [step, compareMachine, compareState]

/-- Equal operands set the comparison code to one. -/
theorem compare_set_equal
    (left right scratchLeft scratchRight output : Nat) :
    step compareMachine
      (compareState 6 left right scratchLeft scratchRight 0 output) =
    some (compareState 10 left right scratchLeft scratchRight 1 output) := by
  simp [step, compareMachine, compareState]

/-- A zero right operand after paired decrements begins the GT path. -/
theorem compare_right_zero_after_pairs
    (left scratchLeft scratchRight output : Nat) :
    step compareMachine
      (compareState 2 left 0 scratchLeft scratchRight 0 output) =
    some (compareState 8 left 0 scratchLeft scratchRight 0 output) := by
  simp [step, compareMachine, compareState]

/-- First GT flag increment. -/
theorem compare_gt_flag_first
    (left scratchLeft scratchRight output : Nat) :
    step compareMachine
      (compareState 8 left 0 scratchLeft scratchRight 0 output) =
    some (compareState 9 left 0 scratchLeft scratchRight 1 output) := by
  simp [step, compareMachine, compareState]

/-- Second GT flag increment. -/
theorem compare_gt_flag_second
    (left scratchLeft scratchRight output : Nat) :
    step compareMachine
      (compareState 9 left 0 scratchLeft scratchRight 1 output) =
    some (compareState 10 left 0 scratchLeft scratchRight 2 output) := by
  simp [step, compareMachine, compareState]

/-- Restore all consumed right units and clear right scratch. -/
theorem compare_restore_right_steps
    (left right scratchLeft scratchRight result output : Nat) :
    Steps compareMachine (2 * scratchRight + 1)
      (compareState 10 left right scratchLeft scratchRight result output)
      (compareState 12 left (right + scratchRight) scratchLeft 0 result output) := by
  induction scratchRight generalizing right with
  | zero =>
      exact Steps.tail (by
        simp [step, compareMachine, compareState]) (Steps.refl _)
  | succ scratchRight ih =>
      have hFirst : step compareMachine
          (compareState 10 left right (scratchLeft) (scratchRight + 1) result output) =
          some (compareState 11 left right scratchLeft scratchRight result output) := by
        simp [step, compareMachine, compareState]
      have hSecond : step compareMachine
          (compareState 11 left right scratchLeft scratchRight result output) =
          some (compareState 10 left (right + 1) scratchLeft scratchRight result output) := by
        simp [step, compareMachine, compareState]
      have hRest := ih (right + 1)
      have hTrace := Steps.tail hFirst (Steps.tail hSecond hRest)
      have hFuel : 2 * (scratchRight + 1) + 1 =
          (2 * scratchRight + 1) + 2 := by omega
      have hValue : (right + 1) + scratchRight =
          right + (scratchRight + 1) := by omega
      simpa [hFuel, hValue, Nat.add_assoc] using hTrace

/-- Restore all consumed left units and clear left scratch. -/
theorem compare_restore_left_steps
    (left right scratchLeft result output : Nat) :
    Steps compareMachine (2 * scratchLeft + 1)
      (compareState 12 left right scratchLeft 0 result output)
      (compareState 14 (left + scratchLeft) right 0 0 result output) := by
  induction scratchLeft generalizing left with
  | zero =>
      exact Steps.tail (by
        simp [step, compareMachine, compareState]) (Steps.refl _)
  | succ scratchLeft ih =>
      have hFirst : step compareMachine
          (compareState 12 left right (scratchLeft + 1) 0 result output) =
          some (compareState 13 left right scratchLeft 0 result output) := by
        simp [step, compareMachine, compareState]
      have hSecond : step compareMachine
          (compareState 13 left right scratchLeft 0 result output) =
          some (compareState 12 (left + 1) right scratchLeft 0 result output) := by
        simp [step, compareMachine, compareState]
      have hRest := ih (left + 1)
      have hTrace := Steps.tail hFirst (Steps.tail hSecond hRest)
      have hFuel : 2 * (scratchLeft + 1) + 1 =
          (2 * scratchLeft + 1) + 2 := by omega
      have hValue : (left + 1) + scratchLeft =
          left + (scratchLeft + 1) := by omega
      simpa [hFuel, hValue, Nat.add_assoc] using hTrace

/-- Complete restoration suffix, independent of the comparison result code. -/
theorem compare_restore_steps
    (left right scratchLeft scratchRight result output : Nat) :
    Steps compareMachine
      ((2 * scratchRight + 1) + (2 * scratchLeft + 1))
      (compareState 10 left right scratchLeft scratchRight result output)
      (compareState 14 (left + scratchLeft) (right + scratchRight) 0 0 result output) := by
  have hRight := compare_restore_right_steps
    left right scratchLeft scratchRight result output
  have hLeft := compare_restore_left_steps
    left (right + scratchRight) scratchLeft result output
  exact Steps.append hRight hLeft

/-- Main phase-complete comparator trace, including exact restoration. -/
theorem compare_steps_aux :
    ∀ total left right,
      left + right = total →
      ∀ scratchLeft scratchRight output,
        Steps compareMachine (compareFuel left right scratchLeft scratchRight)
          (compareState 0 left right scratchLeft scratchRight 0 output)
          (compareState 14 (left + scratchLeft) (right + scratchRight)
            0 0 (compareCode left right) output) := by
  intro total
  induction total using Nat.strong_induction_on with
  | h total ih =>
      intro left right hTotal scratchLeft scratchRight output
      cases left with
      | zero =>
          cases right with
          | zero =>
              have hFirst : step compareMachine
                  (compareState 0 0 0 scratchLeft scratchRight 0 output) =
                  some (compareState 4 0 0 scratchLeft scratchRight 0 output) := by
                exact compare_left_zero 0 scratchLeft scratchRight output
              have hSecond : step compareMachine
                  (compareState 4 0 0 scratchLeft scratchRight 0 output) =
                  some (compareState 6 0 0 scratchLeft scratchRight 0 output) := by
                simp [step, compareMachine, compareState]
              have hThird := compare_set_equal 0 0 scratchLeft scratchRight output
              have hRestore := compare_restore_steps
                0 0 scratchLeft scratchRight 1 output
              have hTrace := Steps.tail hFirst
                (Steps.tail hSecond (Steps.tail hThird hRestore))
              have hFuel :
                  compareFuel 0 0 scratchLeft scratchRight =
                    3 + ((2 * scratchRight + 1) + (2 * scratchLeft + 1)) := by
                simp [compareFuel]
                omega
              simpa [hFuel, compareCode] using hTrace
          | succ right =>
              have hFirst := compare_left_zero (right + 1) scratchLeft scratchRight output
              have hSecond := compare_right_after_left_positive right scratchLeft scratchRight output
              have hThird := compare_record_left_less right scratchLeft (scratchRight) output
              have hFourth := compare_jump_left_less 0 right (scratchLeft) (scratchRight + 1) output
              have hRestore := compare_restore_steps
                0 right scratchLeft (scratchRight + 1) 0 output
              have hTrace := Steps.tail hFirst
                (Steps.tail hSecond (Steps.tail hThird (Steps.tail hFourth hRestore)))
              have hFuel :
                  compareFuel 0 (right + 1) scratchLeft scratchRight =
                    4 + ((2 * (scratchRight + 1) + 1) + (2 * scratchLeft + 1)) := by
                simp [compareFuel]
                omega
              have hRightValue :
                  right + (scratchRight + 1) =
                    (right + 1) + scratchRight := by omega
              simpa [hFuel, compareCode, hRightValue, Nat.add_assoc] using hTrace
      | succ left =>
          cases right with
          | zero =>
              have hFirst := compare_left_positive left 0 scratchLeft scratchRight output
              have hSecond := compare_increment_left_scratch left 0 scratchLeft scratchRight output
              have hThird := compare_right_zero_after_pairs left (scratchLeft + 1) scratchRight output
              have hFourth := compare_gt_flag_first left (scratchLeft + 1) scratchRight output
              have hFifth := compare_gt_flag_second left (scratchLeft + 1) scratchRight output
              have hRestore := compare_restore_steps
                left 0 (scratchLeft + 1) scratchRight 2 output
              have hTrace := Steps.tail hFirst (Steps.tail hSecond
                (Steps.tail hThird (Steps.tail hFourth (Steps.tail hFifth hRestore))))
              have hFuel :
                  compareFuel (left + 1) 0 scratchLeft scratchRight =
                    5 + ((2 * scratchRight + 1) +
                      (2 * (scratchLeft + 1) + 1)) := by
                simp [compareFuel]
                omega
              have hLeftValue :
                  left + (scratchLeft + 1) =
                    (left + 1) + scratchLeft := by omega
              simpa [hFuel, compareCode, hLeftValue, Nat.add_assoc] using hTrace
          | succ right =>
              have hFirst := compare_left_positive left (right + 1)
                scratchLeft scratchRight output
              have hSecond := compare_increment_left_scratch left (right + 1)
                scratchLeft scratchRight output
              have hThird := compare_right_positive left right
                (scratchLeft + 1) scratchRight output
              have hFourth := compare_increment_right_scratch left right
                (scratchLeft + 1) scratchRight output
              have hRest := ih (left + right) (by omega)
                left right rfl (scratchLeft + 1) (scratchRight + 1) output
              have hTrace := Steps.tail hFirst
                (Steps.tail hSecond (Steps.tail hThird (Steps.tail hFourth hRest)))
              have hFuel := compareFuel_succ_succ left right scratchLeft scratchRight
              have hResult := compareCode_succ_succ left right
              have hLeftValue :
                  left + (scratchLeft + 1) =
                    (left + 1) + scratchLeft := by omega
              have hRightValue :
                  right + (scratchRight + 1) =
                    (right + 1) + scratchRight := by omega
              simpa [hTotal, hFuel, hResult, hLeftValue, hRightValue,
                Nat.add_assoc] using hTrace

/-- Compare two registers, preserve both and return 0/1/2 in the result register. -/
theorem compare_steps
    (left right scratchLeft scratchRight output : Nat) :
    Steps compareMachine (compareFuel left right scratchLeft scratchRight)
      (compareState 0 left right scratchLeft scratchRight 0 output)
      (compareState 14 (left + scratchLeft) (right + scratchRight)
        0 0 (compareCode left right) output) :=
  compare_steps_aux (left + right) left right rfl
    scratchLeft scratchRight output

/-- Bounded comparator halts after the exact comparison budget. -/
theorem runFuel_compare_exact
    (left right scratchLeft scratchRight output : Nat) :
    runFuel compareMachine (compareFuel left right scratchLeft scratchRight)
      (compareState 0 left right scratchLeft scratchRight 0 output) =
    .halted (compareState 14 (left + scratchLeft) (right + scratchRight)
      0 0 (compareCode left right) output) := by
  rw [runFuel_of_steps compareMachine
    (compareFuel left right scratchLeft scratchRight)
    (compareState 0 left right scratchLeft scratchRight 0 output)
    (compareState 14 (left + scratchLeft) (right + scratchRight)
      0 0 (compareCode left right) output)
    (compare_steps left right scratchLeft scratchRight output)]
  simp [runFuel, compareMachine, compareState]

/-- The comparison code is defined in the register-valued partial semantics. -/
theorem compare_part_correct
    (left right scratchLeft scratchRight output : Nat) :
    compareCode left right ∈
      runUntilHaltRegister compareMachine
        (compareState 0 left right scratchLeft scratchRight 0 output) 4 :=
  (runUntilHaltRegister_mem_iff_RegisterBigStep
    compareMachine
    (compareState 0 left right scratchLeft scratchRight 0 output)
    4 (compareCode left right)).2 <| by
      have hBig := runFuel_halted_to_RegisterBigStep compareMachine 4
        (compareFuel left right scratchLeft scratchRight)
        (compareState 0 left right scratchLeft scratchRight 0 output)
        (compareState 14 (left + scratchLeft) (right + scratchRight)
          0 0 (compareCode left right) output)
        (runFuel_compare_exact left right scratchLeft scratchRight output)
      simpa [compareState] using hBig

end AINew.Machine.CounterCompare
