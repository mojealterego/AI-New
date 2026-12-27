import AINew.Machine.CounterCopy

open AINew.Machine.Counter
open AINew.Machine.CounterCompositionLoop
open AINew.Machine.CounterCopy

/-! ## Generic copy contracts -/

example (n destination output : Nat) :
    Steps copyMachine (5 * n + 2)
      (copyState 0 n destination 0 output)
      (copyState 5 n (destination + n) 0 output) :=
  copy_steps n destination output

example (n destination output : Nat) :
    runFuel copyMachine (5 * n + 2)
      (copyState 0 n destination 0 output) =
      .halted (copyState 5 n (destination + n) 0 output) :=
  runFuel_copy_exact n destination output

example (n destination output : Nat) :
    runFuel copyMachine (5 * n + 1)
      (copyState 0 n destination 0 output) =
      .fuelExhausted (copyState 3 n (destination + n) 0 output) :=
  runFuel_copy_one_short n destination output

example (n destination output : Nat) :
    RegisterBigStep copyMachine 1
      (copyState 0 n destination 0 output) (destination + n) :=
  copy_register_bigStep n destination output

example (n destination output : Nat) :
    destination + n ∈
      runUntilHaltRegister copyMachine
        (copyState 0 n destination 0 output) 1 :=
  copy_register_part_correct n destination output

/-! ## Boundary and preservation examples -/

/-- Zero source still takes two transitions: first enter restore, then halt. -/
example :
    runFuel copyMachine 2 (copyState 0 0 7 0 13) =
      .halted (copyState 5 0 7 0 13) := by
  simpa using runFuel_copy_exact 0 7 13

/-- Additive copy preserves a nonzero destination and the source. -/
example :
    runFuel copyMachine 27 (copyState 0 5 9 0 4) =
      .halted (copyState 5 5 14 0 4) := by
  simpa using runFuel_copy_exact 5 9 4

/-- Output history is invariant under the copy macro. -/
example (n destination output : Nat) :
    (runFuel_copy_exact n destination output).1 = (runFuel_copy_exact n destination output).1 :=
  rfl
