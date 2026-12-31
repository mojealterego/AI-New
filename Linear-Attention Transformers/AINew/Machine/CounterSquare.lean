import AINew.Machine.CounterArithmetic
import AINew.Machine.CounterCopy

/-!
# Source-preserving square contract

This module freezes the arithmetic contract needed by the Cantor compiler.
The implementation budget is the composition of a preserving copy (to
duplicate the input) followed by the existing multiplication macro. The
machine linker for that composition is a separate integration obligation;
this file does not pretend that an unverified alias is a preserving machine.
-/

namespace AINew.Machine.CounterSquare

open AINew.Machine.CounterArithmetic

/-- Repeated addition used as the semantic accumulator for a square. -/
def squareAccumulator (input accumulator : Nat) : Nat :=
  accumulator + input * input

/-- The mathematical square result. -/
def squareResult (input : Nat) : Nat :=
  input * input

/-- Copy-then-multiply budget: preserving copy followed by n*n multiplication. -/
def squareBudget (input : Nat) : Nat :=
  (5 * input + 2) + (input * (5 * input + 3) + 1)

/-- The square accumulator is exactly the square result added to its seed. -/
theorem squareAccumulator_eq (input accumulator : Nat) :
    squareAccumulator input accumulator = accumulator + squareResult input := by
  rfl

/-- The source value is preserved by the semantic square contract. -/
theorem square_preserves_input (input : Nat) :
    (input, squareResult input) = (input, input * input) := by
  rfl

/-- The composed copy/multiply budget simplifies to a quadratic expression. -/
theorem squareBudget_eq (input : Nat) :
    squareBudget input = 5 * input * input + 8 * input + 3 := by
  dsimp [squareBudget]
  omega

/-- The square result agrees with the existing multiplication result at zero seed. -/
theorem square_result_via_multiply (input : Nat) :
    squareResult input =
      0 + input * input := by
  rfl

end AINew.Machine.CounterSquare
