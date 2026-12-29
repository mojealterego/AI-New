import AINew.Machine.CounterMinMax

open AINew.Machine.Counter
open AINew.Machine.CounterMinMax

/-! ## Generic simultaneous min/max contracts -/

example (left right minimum maximum output : Nat) :
    Steps minMaxMachine (2 * (left + right) + 2)
      (minMaxState 0 left right minimum maximum output)
      (minMaxState 8 0 0
        (minimum + counterMin left right)
        (maximum + counterMax left right) output) :=
  minMax_steps (left + right) left right minimum maximum output rfl

example (left right minimum maximum output : Nat) :
    runFuel minMaxMachine (2 * (left + right) + 2)
      (minMaxState 0 left right minimum maximum output) =
    .halted (minMaxState 8 0 0
      (minimum + counterMin left right)
      (maximum + counterMax left right) output) :=
  runFuel_minMax_exact left right minimum maximum output

example (left right output : Nat) :
    counterMin left right ∈
      runUntilHaltRegister minMaxMachine
        (minMaxState 0 left right 0 0 output) 2 :=
  minMax_part_correct_min left right output

example (left right output : Nat) :
    counterMax left right ∈
      runUntilHaltRegister minMaxMachine
        (minMaxState 0 left right 0 0 output) 3 :=
  minMax_part_correct_max left right output

/-! ## Concrete extrema and boundary regressions -/

/-- The machine computes both extrema for left < right. -/
example :
    runFuel minMaxMachine 28 (minMaxState 0 5 8 0 0 17) =
      .halted (minMaxState 8 0 0 5 8 17) := by
  simpa [counterMin, counterMax] using
    runFuel_minMax_exact 5 8 0 0 17

/-- The machine computes both extrema for left > right. -/
example :
    runFuel minMaxMachine 24 (minMaxState 0 9 2 0 0 23) =
      .halted (minMaxState 8 0 0 2 9 23) := by
  simpa [counterMin, counterMax] using
    runFuel_minMax_exact 9 2 0 0 23

/-- Equal inputs produce equal minimum and maximum. -/
example :
    runFuel minMaxMachine 18 (minMaxState 0 4 4 0 0 3) =
      .halted (minMaxState 8 0 0 4 4 3) := by
  simpa [counterMin, counterMax] using
    runFuel_minMax_exact 4 4 0 0 3

/-- Zero/zero still takes two controller transitions. -/
example :
    runFuel minMaxMachine 2 (minMaxState 0 0 0 0 0 0) =
      .halted (minMaxState 8 0 0 0 0 0) := by
  simpa [counterMin, counterMax] using
    runFuel_minMax_exact 0 0 0 0 0

/-- A zero left input drains only the right operand into maximum. -/
example :
    runFuel minMaxMachine 12 (minMaxState 0 0 5 0 0 11) =
      .halted (minMaxState 8 0 0 0 5 11) := by
  simpa [counterMin, counterMax] using
    runFuel_minMax_exact 0 5 0 0 11

/-- A zero right input drains only the left operand into maximum. -/
example :
    runFuel minMaxMachine 12 (minMaxState 0 5 0 0 0 13) =
      .halted (minMaxState 8 0 0 0 5 13) := by
  simpa [counterMin, counterMax] using
    runFuel_minMax_exact 5 0 0 0 13


/-! ## Exact connection to the Mathlib natural-number extrema -/

example (left right : Nat) :
    counterMin left right = Nat.min left right :=
  counterMin_eq_nat_min left right

example (left right : Nat) :
    counterMax left right = Nat.max left right :=
  counterMax_eq_nat_max left right

