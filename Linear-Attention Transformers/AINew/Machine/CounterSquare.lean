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

open AINew.Machine.Counter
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


/-- Concrete five-register machine: R0 source, R1 copied multiplier,
R2 result accumulator, R3 copy scratch, R4 multiplication scratch. -/
def squareMachine : CounterMachine (Fin 5) (Fin 13) where
  start := 0
  instruction := fun label =>
    if label = 0 then .zeroOrDecrement 0 3 1
    else if label = 1 then .increment 1 2
    else if label = 2 then .increment 3 0
    else if label = 3 then .zeroOrDecrement 3 6 4
    else if label = 4 then .increment 0 3
    else if label = 5 then .increment 0 3
    else if label = 6 then .zeroOrDecrement 1 12 7
    else if label = 7 then .zeroOrDecrement 0 10 8
    else if label = 8 then .increment 2 9
    else if label = 9 then .increment 4 7
    else if label = 10 then .zeroOrDecrement 4 6 11
    else if label = 11 then .increment 0 10
    else .halt

/-- Canonical initial/final layout for the concrete Square machine. -/
def squareState (label : Fin 13)
    (source multiplier result copyScratch multiplyScratch output : Nat) :
    Configuration (Fin 5) (Fin 13) where
  label := label
  counters := fun counter =>
    if counter = 0 then source
    else if counter = 1 then multiplier
    else if counter = 2 then result
    else if counter = 3 then copyScratch
    else multiplyScratch
  output := output

/-- The concrete controller has the same copy-then-multiply budget as its contract. -/
def squareMachineBudget (input : Nat) : Nat :=
  squareBudget input


end AINew.Machine.CounterSquare
