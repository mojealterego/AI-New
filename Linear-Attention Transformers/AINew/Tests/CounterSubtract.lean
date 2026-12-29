import AINew.Machine.CounterSubtract

open AINew.Machine.Counter
open AINew.Machine.CounterSubtract

/-! ## Generic saturating-subtraction contracts -/

example (left right output : Nat) :
    Steps subtractMachine (subtractFuel left right)
      (subtractState 0 left right output)
      (subtractState 2 (left - right) (right - (left + 1)) output) :=
  subtract_steps left right output

example (left right output : Nat) :
    runFuel subtractMachine (subtractFuel left right)
      (subtractState 0 left right output) =
    .halted (subtractState 2 (left - right) (right - (left + 1)) output) :=
  runFuel_subtract_exact left right output

example (left right output : Nat) :
    left - right ∈
      runUntilHaltRegister subtractMachine
        (subtractState 0 left right output) 0 :=
  subtract_part_correct left right output

/-! ## Boundary and arithmetic regressions -/

/-- 9-4 leaves 5 in the first register and consumes the second. -/
example :
    runFuel subtractMachine 9 (subtractState 0 9 4 17) =
      .halted (subtractState 2 5 0 17) := by
  simpa [subtractFuel] using runFuel_subtract_exact 9 4 17

/-- 3-8 saturates to zero and leaves the post-termination right residual. -/
example :
    runFuel subtractMachine 8 (subtractState 0 3 8 23) =
      .halted (subtractState 2 0 4 23) := by
  simpa [subtractFuel] using runFuel_subtract_exact 3 8 23

/-- Subtracting zero costs one zero-test and preserves the minuend. -/
example :
    runFuel subtractMachine 1 (subtractState 0 12 0 5) =
      .halted (subtractState 2 12 0 5) := by
  simpa [subtractFuel] using runFuel_subtract_exact 12 0 5

/-- Zero minus zero also terminates in one transition. -/
example :
    runFuel subtractMachine 1 (subtractState 0 0 0 0) =
      .halted (subtractState 2 0 0 0) := by
  simpa [subtractFuel] using runFuel_subtract_exact 0 0 0

/-- A zero minuend with positive subtrahend halts after the unmatched right decrement. -/
example :
    runFuel subtractMachine 2 (subtractState 0 0 5 11) =
      .halted (subtractState 2 0 4 11) := by
  simpa [subtractFuel] using runFuel_subtract_exact 0 5 11
