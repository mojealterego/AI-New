import AINew.Machine.CounterSquare
import AINew.Machine.CantorPairing

open AINew.Machine.CounterSquare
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
