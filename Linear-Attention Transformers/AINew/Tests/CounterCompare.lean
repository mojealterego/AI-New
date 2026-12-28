import AINew.Machine.CounterCompare

open AINew.Machine.Counter
open AINew.Machine.CounterCompare

/-! ## Generic source-preserving comparison contracts -/

example (left right scratchLeft scratchRight output : Nat) :
    Steps compareMachine (compareFuel left right scratchLeft scratchRight)
      (compareState 0 left right scratchLeft scratchRight 0 output)
      (compareState 14 (left + scratchLeft) (right + scratchRight)
        0 0 (compareCode left right) output) :=
  compare_steps left right scratchLeft scratchRight output

example (left right scratchLeft scratchRight output : Nat) :
    runFuel compareMachine (compareFuel left right scratchLeft scratchRight)
      (compareState 0 left right scratchLeft scratchRight 0 output) =
    .halted (compareState 14 (left + scratchLeft) (right + scratchRight)
      0 0 (compareCode left right) output) :=
  runFuel_compare_exact left right scratchLeft scratchRight output

example (left right scratchLeft scratchRight output : Nat) :
    compareCode left right ∈
      runUntilHaltRegister compareMachine
        (compareState 0 left right scratchLeft scratchRight 0 output) 4 :=
  compare_part_correct left right scratchLeft scratchRight output

/-! ## Concrete ordering and restoration regressions -/

/-- Strictly smaller left operand is encoded by zero. -/
example : compareCode 3 8 = 0 := by
  rfl

/-- Equal operands are encoded by one. -/
example : compareCode 8 8 = 1 := by
  rfl

/-- Strictly greater left operand is encoded by two. -/
example : compareCode 9 2 = 2 := by
  rfl

/-- Comparison preserves both inputs, restores initial scratch and preserves output. -/
example :
    runFuel compareMachine 58 (compareState 0 5 8 2 3 0 41) =
      .halted (compareState 14 7 11 0 0 0 41) := by
  simpa [compareFuel, compareCode] using
    runFuel_compare_exact 5 8 2 3 41

/-- Equality path records one and restores both nonempty scratch registers. -/
example :
    runFuel compareMachine 41 (compareState 0 3 3 4 2 0 13) =
      .halted (compareState 14 7 5 0 0 1 13) := by
  simpa [compareFuel, compareCode] using
    runFuel_compare_exact 3 3 4 2 13

/-- Greater-than path records two and restores the source registers. -/
example :
    runFuel compareMachine 27 (compareState 0 4 1 2 3 0 6) =
      .halted (compareState 14 6 4 0 0 2 6) := by
  simpa [compareFuel, compareCode] using
    runFuel_compare_exact 4 1 2 3 6

/-- Zero/zero still follows the equality controller and performs restoration. -/
example :
    runFuel compareMachine 5 (compareState 0 0 0 0 0 0 0) =
      .halted (compareState 14 0 0 0 0 1 0) := by
  simpa [compareFuel, compareCode] using
    runFuel_compare_exact 0 0 0 0 0


/-! ## Machine result-code decoding -/

example (left right : Nat) :
    compareCode left right = 0 ↔ left < right :=
  compareCode_eq_zero_iff left right

example (left right : Nat) :
    compareCode left right = 1 ↔ left = right :=
  compareCode_eq_one_iff left right

example (left right : Nat) :
    compareCode left right = 2 ↔ right < left :=
  compareCode_eq_two_iff left right

