import AINew.Machine.CounterSquare
import AINew.Machine.CantorPairing

open AINew.Machine.CounterSquare
open AINew.Machine.Counter
open AINew.Machine.CantorPairing

example (input accumulator : Nat) :
    squareAccumulator input accumulator = accumulator + input * input :=
  squareAccumulator_eq input accumulator

example (input : Nat) :
    (input, squareResult input) = (input, input * input) :=
  square_preserves_input input

example (input : Nat) :
    squareBudget input = 5 * input * input + 8 * input + 3 :=
  squareBudget_eq input

example : squareResult 7 = 49 := by
  rfl

example : squareBudget 0 = 3 := by
  rfl

example : squareBudget 3 = 72 := by
  norm_num [squareBudget]

example (left right : Nat) :
    cantorPair left right = Nat.pair left right :=
  cantorPair_eq_nat_pair left right

example : cantorPair 2 5 = 27 := by
  norm_num [cantorPair, cantorPairLeftBranch]

example : cantorPair 5 2 = 32 := by
  norm_num [cantorPair, cantorPairRightBranch]

example : cantorPair 4 4 = 24 := by
  norm_num [cantorPair, cantorPairRightBranch]

example (left right : Nat) (h : left < right) :
    cantorPair left right = right * right + left :=
  cantorPair_left_branch left right h

example (left right : Nat) (h : ¬ left < right) :
    cantorPair left right = left * left + left + right :=
  cantorPair_right_branch left right h

example (input output : Nat) :
    Steps squareMachine (squareBudget input)
      (squareState 0 input 0 0 0 0 output)
      (squareState 12 input 0 (input * input) 0 0 output) :=
  square_steps input output

example (input output : Nat) :
    runFuel squareMachine (squareBudget input)
      (squareState 0 input 0 0 0 0 output) =
      .halted (squareState 12 input 0 (input * input) 0 0 output) :=
  runFuel_square_exact input output

example (input output : Nat) :
    input * input ∈
      runUntilHaltRegister squareMachine
        (squareState 0 input 0 0 0 0 output) 2 :=
  square_part_correct input output

example :
    runFuel squareMachine (squareBudget 3)
      (squareState 0 3 0 0 0 7) =
      .halted (squareState 12 3 0 9 0 7) := by
  simpa [squareBudget] using runFuel_square_exact 3 7

example (code : Nat) :
    cantorUnpairBySqrt code = Nat.unpair code :=
  cantorUnpairBySqrt_eq_nat_unpair code

example (code : Nat) :
    cantorPair (cantorUnpairBySqrt code).1
      (cantorUnpairBySqrt code).2 = code :=
  cantorPair_unpair code

example (left right : Nat) :
    cantorUnpairBySqrt (cantorPair left right) = (left, right) :=
  unpair_pair left right

example : cantorUnpairBySqrt 27 = (2, 5) := by
  norm_num [cantorUnpairBySqrt]

example (code : Nat) :
    leftProjectionResult code = (Nat.unpair code).1 :=
  leftProjectionResult_eq code

example (code : Nat) :
    rightProjectionResult code = (Nat.unpair code).2 :=
  rightProjectionResult_eq code

example (left right : Nat) :
    leftProjectionResult (cantorPair left right) = left :=
  leftProjectionResult_pair left right

example (left right : Nat) :
    rightProjectionResult (cantorPair left right) = right :=
  rightProjectionResult_pair left right

example : leftProjectionResult 27 = 2 := by
  norm_num [leftProjectionResult, cantorUnpairBySqrt]

example : rightProjectionResult 27 = 5 := by
  norm_num [rightProjectionResult, cantorUnpairBySqrt]
