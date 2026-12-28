import AINew.Machine.CounterArithmetic

open AINew.Machine.Counter
open AINew.Machine.CounterCompositionLoop
open AINew.Machine.CounterArithmetic

/-! ## Generic multiplication contracts -/

example (multiplicand multiplier accumulator output : Nat) :
    Steps multiplyMachine
      (multiplier * (5 * multiplicand + 3) + 1)
      (multiplyState 0 multiplicand multiplier accumulator 0 output)
      (multiplyState 7 multiplicand 0
        (multiplyAccumulator multiplicand multiplier accumulator) 0 output) :=
  multiply_steps multiplicand multiplier accumulator output

example (multiplicand multiplier accumulator output : Nat) :
    runFuel multiplyMachine
      (multiplier * (5 * multiplicand + 3) + 1)
      (multiplyState 0 multiplicand multiplier accumulator 0 output) =
    .halted (multiplyState 7 multiplicand 0
      (multiplyAccumulator multiplicand multiplier accumulator) 0 output) :=
  runFuel_multiply_exact multiplicand multiplier accumulator output

example (multiplicand multiplier accumulator output : Nat) :
    runFuel multiplyMachine
      (multiplier * (5 * multiplicand + 3))
      (multiplyState 0 multiplicand multiplier accumulator 0 output) =
    .fuelExhausted (multiplyState 0 multiplicand 0
      (multiplyAccumulator multiplicand multiplier accumulator) 0 output) :=
  runFuel_multiply_one_short multiplicand multiplier accumulator output

example (multiplicand multiplier accumulator output : Nat) :
    RegisterBigStep multiplyMachine 2
      (multiplyState 0 multiplicand multiplier accumulator 0 output)
      (accumulator + multiplicand * multiplier) :=
  multiply_steps_result multiplicand multiplier accumulator output

example (multiplicand multiplier accumulator output : Nat) :
    accumulator + multiplicand * multiplier ∈
      runUntilHaltRegister multiplyMachine
        (multiplyState 0 multiplicand multiplier accumulator 0 output) 2 :=
  multiply_part_correct multiplicand multiplier accumulator output

/-! ## Concrete multiplication and boundary regressions -/

/-- 7*9 is added to an initial accumulator of 11. -/
example :
    runFuel multiplyMachine 496 (multiplyState 0 7 9 11 0 19) =
      .halted (multiplyState 7 7 0 74 0 19) := by
  simpa [multiplyAccumulator_eq] using
    runFuel_multiply_exact 7 9 11 19

/-- Zero multiplier still takes the single outer zero-test transition. -/
example :
    runFuel multiplyMachine 1 (multiplyState 0 8 0 13 0 5) =
      .halted (multiplyState 7 8 0 13 0 5) := by
  simpa using runFuel_multiply_exact 8 0 13 5

/-- Zero multiplicand consumes the multiplier but leaves the accumulator unchanged. -/
example :
    runFuel multiplyMachine 13 (multiplyState 0 0 4 17 0 3) =
      .halted (multiplyState 7 0 0 17 0 3) := by
  simpa using runFuel_multiply_exact 0 4 17 3

/-- The multiplier zero-test remains exactly one transition beyond the short budget. -/
example :
    runFuel multiplyMachine 495 (multiplyState 0 7 9 11 0 19) =
      .fuelExhausted (multiplyState 0 7 0 74 0 19) := by
  simpa using runFuel_multiply_one_short 7 9 11 19
