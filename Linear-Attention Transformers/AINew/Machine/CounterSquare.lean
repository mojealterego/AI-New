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



/-- Copy phase: duplicate the source into R1 and R3 while consuming R0. -/
theorem square_copy_forward_steps
    (n output : Nat) :
    Steps squareMachine (3 * n + 1)
      (squareState 0 n 0 0 0 0 output)
      (squareState 3 0 n n 0 0 output) := by
  induction n with
  | zero =>
      exact Steps.tail (by simp [step, squareMachine, squareState]) (Steps.refl _)
  | succ n ih =>
      have hFirst :
          step squareMachine (squareState 0 (n + 1) 0 0 0 0 output) =
            some (squareState 1 n 0 0 0 0 output) := by
        simp [step, squareMachine, squareState]
      have hSecond :
          step squareMachine (squareState 1 n 0 0 0 0 output) =
            some (squareState 2 n 1 0 0 0 output) := by
        simp [step, squareMachine, squareState]
      have hThird :
          step squareMachine (squareState 2 n 1 0 0 0 output) =
            some (squareState 0 n 1 1 0 0 output) := by
        simp [step, squareMachine, squareState]
      have hRest := ih output
      have hTrace := Steps.tail hFirst (Steps.tail hSecond (Steps.tail hThird hRest))
      have hFuel : 3 * (n + 1) + 1 = (3 * n + 1) + 3 := by omega
      simpa [squareState, hFuel, Nat.add_assoc] using hTrace

/-- Copy phase: restore R0 from R3 and enter the multiplication controller. -/
theorem square_copy_restore_steps
    (n output : Nat) :
    Steps squareMachine (2 * n + 1)
      (squareState 3 0 n n 0 0 output)
      (squareState 6 n n 0 0 0 output) := by
  induction n with
  | zero =>
      exact Steps.tail (by simp [step, squareMachine, squareState]) (Steps.refl _)
  | succ n ih =>
      have hFirst :
          step squareMachine (squareState 3 0 (n + 1) (n + 1) 0 0 output) =
            some (squareState 4 0 (n + 1) n 0 0 output) := by
        simp [step, squareMachine, squareState]
      have hSecond :
          step squareMachine (squareState 4 0 (n + 1) n 0 0 output) =
            some (squareState 3 1 (n + 1) n 0 0 output) := by
        simp [step, squareMachine, squareState]
      have hRest := ih output
      have hTrace := Steps.tail hFirst (Steps.tail hSecond hRest)
      have hFuel : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
      simpa [squareState, hFuel, Nat.add_assoc] using hTrace

/-- Complete source duplication before multiplication. -/
theorem square_copy_steps (n output : Nat) :
    Steps squareMachine (5 * n + 2)
      (squareState 0 n 0 0 0 0 output)
      (squareState 6 n n 0 0 0 output) := by
  have hForward := square_copy_forward_steps n output
  have hRestore := square_copy_restore_steps n output
  have hTrace := Steps.append hForward hRestore
  have hFuel : (3 * n + 1) + (2 * n + 1) = 5 * n + 2 := by omega
  simpa [hFuel, Nat.add_assoc] using hTrace

/-- Multiplication forward loop, retaining the scratch amount for restoration. -/
theorem square_product_forward_steps
    (n multiplier accumulator scratch output : Nat) :
    Steps squareMachine (3 * n + 1)
      (squareState 7 n multiplier accumulator 0 scratch output)
      (squareState 10 0 multiplier (accumulator + n) n scratch output) := by
  induction n generalizing accumulator scratch with
  | zero =>
      exact Steps.tail
        (by simp [step, squareMachine, squareState])
        (Steps.refl _)
  | succ n ih =>
      have hFirst :
          step squareMachine
            (squareState 7 (n + 1) multiplier accumulator 0 scratch output) =
            some (squareState 8 n multiplier accumulator 0 scratch output) := by
        simp [step, squareMachine, squareState]
      have hSecond :
          step squareMachine
            (squareState 8 n multiplier accumulator 0 scratch output) =
            some (squareState 9 n multiplier (accumulator + 1) 0 scratch output) := by
        simp [step, squareMachine, squareState]
      have hThird :
          step squareMachine
            (squareState 9 n multiplier (accumulator + 1) 0 scratch output) =
            some (squareState 7 n multiplier (accumulator + 1) 1 scratch output) := by
        simp [step, squareMachine, squareState]
      have hRest := ih (accumulator + 1) (scratch + 1) output
      have hTrace := Steps.tail hFirst (Steps.tail hSecond (Steps.tail hThird hRest))
      have hFuel : 3 * (n + 1) + 1 = (3 * n + 1) + 3 := by omega
      have hAccumulator : (accumulator + 1) + n = accumulator + (n + 1) := by omega
      have hScratch : (scratch + 1) + n = scratch + (n + 1) := by omega
      simpa [squareState, hFuel, hAccumulator, hScratch, Nat.add_assoc] using hTrace

/-- Multiplication restoration loop, preserving the original multiplicand. -/
theorem square_product_restore_steps
    (n source multiplier accumulator output : Nat) :
    Steps squareMachine (2 * n + 1)
      (squareState 10 source multiplier accumulator n 0 output)
      (squareState 6 (source + n) multiplier accumulator 0 0 output) := by
  induction n generalizing source with
  | zero =>
      exact Steps.tail
        (by simp [step, squareMachine, squareState])
        (Steps.refl _)
  | succ n ih =>
      have hFirst :
          step squareMachine
            (squareState 10 source multiplier accumulator (n + 1) 0 output) =
            some (squareState 11 source multiplier accumulator n 0 output) := by
        simp [step, squareMachine, squareState]
      have hSecond :
          step squareMachine
            (squareState 11 source multiplier accumulator n 0 output) =
            some (squareState 10 (source + 1) multiplier accumulator n 0 output) := by
        simp [step, squareMachine, squareState]
      have hRest := ih (source + 1) multiplier accumulator output
      have hTrace := Steps.tail hFirst (Steps.tail hSecond hRest)
      have hFuel : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
      have hSource : (source + 1) + n = source + (n + 1) := by omega
      simpa [squareState, hFuel, hSource, Nat.add_assoc] using hTrace

/-- One complete multiplication cycle consumes one multiplier unit. -/
theorem square_product_cycle_steps
    (source multiplier accumulator output : Nat) :
    Steps squareMachine (5 * source + 2)
      (squareState 7 source multiplier accumulator 0 0 output)
      (squareState 6 source multiplier (accumulator + source) 0 0 output) := by
  have hForward := square_product_forward_steps
    source multiplier accumulator 0 output
  have hRestore := square_product_restore_steps
    source 0 multiplier (accumulator + source) output
  have hTrace := Steps.append hForward hRestore
  have hFuel : (3 * source + 1) + (2 * source + 1) = 5 * source + 2 := by omega
  simpa [squareState, hFuel, Nat.add_assoc] using hTrace

/-- Multiplication phase with a preserved source and an arbitrary seed. -/
theorem square_multiply_steps_aux
    (source multiplier accumulator output : Nat) :
    Steps squareMachine (multiplier * (5 * source + 3) + 1)
      (squareState 6 source multiplier accumulator 0 0 output)
      (squareState 12 source 0 (accumulator + source * multiplier) 0 0 output) := by
  induction multiplier generalizing accumulator with
  | zero =>
      have hFinal :
          step squareMachine (squareState 6 source 0 accumulator 0 0 output) =
            some (squareState 12 source 0 accumulator 0 0 output) := by
        simp [step, squareMachine, squareState]
      exact Steps.tail hFinal (Steps.refl _)
  | succ multiplier ih =>
      have hOuter :
          step squareMachine
            (squareState 6 source (multiplier + 1) accumulator 0 0 output) =
            some (squareState 7 source multiplier accumulator 0 0 output) := by
        simp [step, squareMachine, squareState]
      have hCycle := square_product_cycle_steps
        source multiplier accumulator output
      have hRest := ih (accumulator + source)
      have hTrace := Steps.append
        (Steps.tail hOuter hCycle) hRest
      have hFuel :
          (multiplier + 1) * (5 * source + 3) + 1 =
            (5 * source + 3) +
              (multiplier * (5 * source + 3) + 1) := by
        rw [Nat.add_mul, Nat.one_mul]
        ac_rfl
      simpa [squareState, squareAccumulator_eq, hFuel, Nat.add_assoc] using hTrace

/-- Exact execution of the concrete source-preserving Square machine. -/
theorem square_steps (input output : Nat) :
    Steps squareMachine (squareBudget input)
      (squareState 0 input 0 0 0 0 output)
      (squareState 12 input 0 (input * input) 0 0 output) := by
  have hCopy := square_copy_steps input output
  have hMultiply := square_multiply_steps_aux input input 0 output
  have hTrace := Steps.append hCopy hMultiply
  have hFuel :
      (5 * input + 2) + (input * (5 * input + 3) + 1) =
        squareBudget input := by
    rfl
  simpa [hFuel, squareState, squareBudget, Nat.add_assoc] using hTrace

/-- Bounded evaluation halts at the exact Square budget. -/
theorem runFuel_square_exact (input output : Nat) :
    runFuel squareMachine (squareBudget input)
      (squareState 0 input 0 0 0 0 output) =
      .halted (squareState 12 input 0 (input * input) 0 0 output) := by
  rw [runFuel_of_steps squareMachine
    (squareBudget input)
    (squareState 0 input 0 0 0 0 output)
    (squareState 12 input 0 (input * input) 0 0 output)
    (square_steps input output)]
  simp [runFuel, squareMachine, squareState]

/-- The square result is defined in the register-valued partial semantics. -/
theorem square_part_correct (input output : Nat) :
    input * input ∈
      runUntilHaltRegister squareMachine
        (squareState 0 input 0 0 0 0 output) 2 := by
  apply (runUntilHaltRegister_mem_iff_RegisterBigStep
    squareMachine (squareState 0 input 0 0 0 0 output) 2
    (input * input)).2
  have hRun := runFuel_square_exact input output
  have hBig := runFuel_halted_to_RegisterBigStep squareMachine 2
    (squareBudget input)
    (squareState 0 input 0 0 0 0 output)
    (squareState 12 input 0 (input * input) 0 0 output) hRun
  simpa [squareState] using hBig

end AINew.Machine.CounterSquare
