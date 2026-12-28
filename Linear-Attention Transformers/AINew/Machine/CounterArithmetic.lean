import AINew.Machine.CounterBigStep
import AINew.Machine.CounterCompositionLoop

/-!
# Arithmetic macros for the Cantor compiler

This module adds a multiplication macro using only zero/decrement,
increment and halt. The multiplicand is preserved, the multiplier is
consumed, the destination is incremented by their product, scratch is
returned to zero, and the Emit history is unchanged.

The source-preserving additive macro is available in CounterCopy.lean.
-/

namespace AINew.Machine.CounterArithmetic

open AINew.Machine.Counter
open AINew.Machine.CounterCompositionLoop

/-- Repeated addition into an accumulator. -/
def multiplyAccumulator (multiplicand : Nat) : Nat → Nat → Nat
  | 0, accumulator => accumulator
  | iterations + 1, accumulator =>
      multiplyAccumulator multiplicand iterations
        (accumulator + multiplicand)

/-- Repeated addition is ordinary natural multiplication. -/
theorem multiplyAccumulator_eq (multiplicand iterations accumulator : Nat) :
    multiplyAccumulator multiplicand iterations accumulator =
      accumulator + multiplicand * iterations := by
  induction iterations generalizing accumulator with
  | zero =>
      simp [multiplyAccumulator]
  | succ iterations ih =>
      rw [multiplyAccumulator, ih]
      rw [Nat.mul_succ]
      omega

/--
Four-register multiplication machine:
- 0: multiplicand (preserved);
- 1: multiplier (consumed);
- 2: accumulator/result (additive);
- 3: scratch (restored to zero).
Labels 0–5 implement the nested loops; label 7 halts.
-/
def multiplyMachine : CounterMachine (Fin 4) (Fin 8) where
  start := 0
  instruction := fun label =>
    if label = 0 then .zeroOrDecrement 1 7 1
    else if label = 1 then .zeroOrDecrement 0 4 2
    else if label = 2 then .increment 2 3
    else if label = 3 then .increment 3 1
    else if label = 4 then .zeroOrDecrement 3 0 5
    else if label = 5 then .increment 0 4
    else .halt

/-- Canonical configuration for the multiplication macro. -/
def multiplyState (label : Fin 8)
    (multiplicand multiplier accumulator scratch output : Nat) :
    Configuration (Fin 4) (Fin 8) where
  label := label
  counters := fun counter =>
    if counter = 0 then multiplicand
    else if counter = 1 then multiplier
    else if counter = 2 then accumulator
    else scratch
  output := output

/-- Outer loop consumes one multiplier unit before entering the additive copy. -/
theorem multiply_outer_positive
    (multiplicand multiplier accumulator output : Nat) :
    step multiplyMachine
      (multiplyState 0 multiplicand (multiplier + 1) accumulator 0 output) =
    some (multiplyState 1 multiplicand multiplier accumulator 0 output) := by
  simp [step, multiplyMachine, multiplyState]

/-- A zero multiplier exits directly to the halt label. -/
theorem multiply_outer_zero
    (multiplicand accumulator output : Nat) :
    step multiplyMachine
      (multiplyState 0 multiplicand 0 accumulator 0 output) =
    some (multiplyState 7 multiplicand 0 accumulator 0 output) := by
  simp [step, multiplyMachine, multiplyState]

/-- Positive multiplicand: consume one unit and enter accumulator increment. -/
theorem multiply_source_positive
    (multiplicand multiplier accumulator scratch output : Nat) :
    step multiplyMachine
      (multiplyState 1 (multiplicand + 1) multiplier accumulator scratch output) =
    some (multiplyState 2 multiplicand multiplier accumulator scratch output) := by
  simp [step, multiplyMachine, multiplyState]

/-- Add one to the accumulator. -/
theorem multiply_increment_accumulator
    (multiplicand multiplier accumulator scratch output : Nat) :
    step multiplyMachine
      (multiplyState 2 multiplicand multiplier accumulator scratch output) =
    some (multiplyState 3 multiplicand multiplier (accumulator + 1) scratch output) := by
  simp [step, multiplyMachine, multiplyState]

/-- Add one to scratch and return to the multiplicand test. -/
theorem multiply_increment_scratch
    (multiplicand multiplier accumulator scratch output : Nat) :
    step multiplyMachine
      (multiplyState 3 multiplicand multiplier accumulator scratch output) =
    some (multiplyState 1 multiplicand multiplier accumulator (scratch + 1) output) := by
  simp [step, multiplyMachine, multiplyState]

/-- A zero multiplicand starts the scratch restoration pass. -/
theorem multiply_source_zero
    (multiplier accumulator scratch output : Nat) :
    step multiplyMachine
      (multiplyState 1 0 multiplier accumulator scratch output) =
    some (multiplyState 4 0 multiplier accumulator scratch output) := by
  simp [step, multiplyMachine, multiplyState]

/-- Positive scratch consumes one unit and enters multiplicand restoration. -/
theorem multiply_restore_positive
    (multiplicand multiplier accumulator scratch output : Nat) :
    step multiplyMachine
      (multiplyState 4 multiplicand multiplier accumulator (scratch + 1) output) =
    some (multiplyState 5 multiplicand multiplier accumulator scratch output) := by
  simp [step, multiplyMachine, multiplyState]

/-- Restore one unit to multiplicand and return to the scratch test. -/
theorem multiply_restore_source
    (multiplicand multiplier accumulator scratch output : Nat) :
    step multiplyMachine
      (multiplyState 5 multiplicand multiplier accumulator scratch output) =
    some (multiplyState 4 (multiplicand + 1) multiplier accumulator scratch output) := by
  simp [step, multiplyMachine, multiplyState]

/-- Empty scratch ends one additive pass and returns to the multiplier test. -/
theorem multiply_restore_zero
    (multiplicand multiplier accumulator output : Nat) :
    step multiplyMachine
      (multiplyState 4 multiplicand multiplier accumulator 0 output) =
    some (multiplyState 0 multiplicand multiplier accumulator 0 output) := by
  simp [step, multiplyMachine, multiplyState]

/-- First multiplication phase: add the multiplicand into the accumulator and scratch. -/
theorem multiply_copy_forward_steps
    (n multiplier accumulator scratch output : Nat) :
    Steps multiplyMachine (3 * n + 1)
      (multiplyState 1 n multiplier accumulator scratch output)
      (multiplyState 4 0 multiplier (accumulator + n) (scratch + n) output) := by
  induction n generalizing accumulator scratch with
  | zero =>
      exact Steps.tail
        (multiply_source_zero multiplier accumulator scratch output)
        (Steps.refl _)
  | succ n ih =>
      have hFirst := multiply_source_positive n multiplier accumulator scratch output
      have hSecond := multiply_increment_accumulator n multiplier accumulator scratch output
      have hThird := multiply_increment_scratch n multiplier (accumulator + 1) scratch output
      have hRest := ih (accumulator + 1) (scratch + 1)
      have hTrace := Steps.tail hFirst (Steps.tail hSecond (Steps.tail hThird hRest))
      have hFuel : 3 * (n + 1) + 1 = (3 * n + 1) + 3 := by omega
      have hAccumulator : (accumulator + 1) + n = accumulator + (n + 1) := by omega
      have hScratch : (scratch + 1) + n = scratch + (n + 1) := by omega
      simpa [hFuel, hAccumulator, hScratch, Nat.add_assoc] using hTrace

/-- Second multiplication phase: restore multiplicand and clear scratch. -/
theorem multiply_copy_restore_steps
    (n multiplicand multiplier accumulator output : Nat) :
    Steps multiplyMachine (2 * n + 1)
      (multiplyState 4 multiplicand multiplier accumulator n output)
      (multiplyState 0 (multiplicand + n) multiplier accumulator 0 output) := by
  induction n generalizing multiplicand with
  | zero =>
      exact Steps.tail
        (multiply_restore_zero multiplicand multiplier accumulator output)
        (Steps.refl _)
  | succ n ih =>
      have hFirst := multiply_restore_positive multiplicand multiplier accumulator n output
      have hSecond := multiply_restore_source multiplicand multiplier accumulator n output
      have hRest := ih (multiplicand + 1)
      have hTrace := Steps.tail hFirst (Steps.tail hSecond hRest)
      have hFuel : 2 * (n + 1) + 1 = (2 * n + 1) + 2 := by omega
      have hMultiplicand : (multiplicand + 1) + n = multiplicand + (n + 1) := by omega
      simpa [hFuel, hMultiplicand, Nat.add_assoc] using hTrace

/-- One complete additive pass preserves multiplicand and adds it to the accumulator. -/
theorem multiply_copy_steps
    (multiplicand multiplier accumulator output : Nat) :
    Steps multiplyMachine (5 * multiplicand + 2)
      (multiplyState 1 multiplicand multiplier accumulator 0 output)
      (multiplyState 0 multiplicand multiplier
        (accumulator + multiplicand) 0 output) := by
  have hForward := multiply_copy_forward_steps
    multiplicand multiplier accumulator 0 output
  have hRestore := multiply_copy_restore_steps
    multiplicand 0 multiplier (accumulator + multiplicand) output
  have hCombined := Steps.append hForward hRestore
  have hFuel : (3 * multiplicand + 1) + (2 * multiplicand + 1) =
      5 * multiplicand + 2 := by omega
  simpa [hFuel, Nat.add_assoc] using hCombined

/-- Exact execution of the multiplication macro. The multiplier is consumed. -/
theorem multiply_steps
    (multiplicand multiplier accumulator output : Nat) :
    Steps multiplyMachine
      (multiplier * (5 * multiplicand + 3) + 1)
      (multiplyState 0 multiplicand multiplier accumulator 0 output)
      (multiplyState 7 multiplicand 0
        (multiplyAccumulator multiplicand multiplier accumulator) 0 output) := by
  induction multiplier generalizing accumulator with
  | zero =>
      exact Steps.tail
        (multiply_outer_zero multiplicand accumulator output)
        (Steps.refl _)
  | succ multiplier ih =>
      have hOuter := multiply_outer_positive multiplicand multiplier accumulator output
      have hCopy := multiply_copy_steps multiplicand multiplier accumulator output
      have hRest := ih (accumulator + multiplicand)
      have hCombined := Steps.tail hOuter (Steps.append hCopy hRest)
      have hFuel :
          (multiplier + 1) * (5 * multiplicand + 3) + 1 =
            (5 * multiplicand + 3) +
              (multiplier * (5 * multiplicand + 3) + 1) := by omega
      simpa [multiplyAccumulator, hFuel, Nat.add_assoc] using hCombined

/-- Bounded evaluation halts after the exact multiplication budget. -/
theorem runFuel_multiply_exact
    (multiplicand multiplier accumulator output : Nat) :
    runFuel multiplyMachine
      (multiplier * (5 * multiplicand + 3) + 1)
      (multiplyState 0 multiplicand multiplier accumulator 0 output) =
    .halted (multiplyState 7 multiplicand 0
      (multiplyAccumulator multiplicand multiplier accumulator) 0 output) := by
  rw [runFuel_of_steps multiplyMachine
    (multiplier * (5 * multiplicand + 3) + 1)
    (multiplyState 0 multiplicand multiplier accumulator 0 output)
    (multiplyState 7 multiplicand 0
      (multiplyAccumulator multiplicand multiplier accumulator) 0 output)
    (multiply_steps multiplicand multiplier accumulator output)]
  simp [runFuel, multiplyMachine]

/-- One less than the exact budget stops at the final zero test of the multiplier. -/
theorem runFuel_multiply_one_short
    (multiplicand multiplier accumulator output : Nat) :
    runFuel multiplyMachine
      (multiplier * (5 * multiplicand + 3))
      (multiplyState 0 multiplicand multiplier accumulator 0 output) =
    .fuelExhausted (multiplyState 0 multiplicand 0
      (multiplyAccumulator multiplicand multiplier accumulator) 0 output) := by
  induction multiplier generalizing accumulator with
  | zero =>
      simp [runFuel, multiplyMachine, multiplyState]
  | succ multiplier ih =>
      have hOuter := multiply_outer_positive multiplicand multiplier accumulator output
      have hCopy := multiply_copy_steps multiplicand multiplier accumulator output
      have hRest := ih (accumulator + multiplicand)
      have hSteps := Steps.append hCopy hRest
      have hFuel :
          (5 * multiplicand + 2) +
              (multiplier * (5 * multiplicand + 3)) =
            (multiplier + 1) * (5 * multiplicand + 3) := by omega
      have hTrace :
          Steps multiplyMachine
            ((multiplier + 1) * (5 * multiplicand + 3))
            (multiplyState 1 multiplicand (multiplier + 1) accumulator 0 output)
            (multiplyState 0 multiplicand 0
              (multiplyAccumulator multiplicand (multiplier + 1) accumulator) 0 output) := by
        simpa [multiplyAccumulator, hFuel, Nat.add_assoc] using hSteps
      have hOuterLift := Steps.tail hOuter hTrace
      have hBudget :
          (multiplier + 1) * (5 * multiplicand + 3) + 1 =
            (multiplier + 1) * (5 * multiplicand + 3) + 1 := rfl
      have hRun := runFuel_of_steps multiplyMachine
        ((multiplier + 1) * (5 * multiplicand + 3) + 1)
        (multiplyState 0 multiplicand (multiplier + 1) accumulator 0 output)
        (multiplyState 0 multiplicand 0
          (multiplyAccumulator multiplicand (multiplier + 1) accumulator) 0 output)
        hOuterLift
      rw [hRun]
      simp [runFuel, multiplyMachine, multiplyState]

/-- The product is added to the accumulator. -/
theorem multiply_steps_result
    (multiplicand multiplier accumulator output : Nat) :
    RegisterBigStep multiplyMachine 2
      (multiplyState 0 multiplicand multiplier accumulator 0 output)
      (accumulator + multiplicand * multiplier) := by
  have hRun := runFuel_multiply_exact multiplicand multiplier accumulator output
  have hBig := runFuel_halted_to_RegisterBigStep
    multiplyMachine 2
    (multiplier * (5 * multiplicand + 3) + 1)
    (multiplyState 0 multiplicand multiplier accumulator 0 output)
    (multiplyState 7 multiplicand 0
      (multiplyAccumulator multiplicand multiplier accumulator) 0 output)
    hRun
  have hValue :
      multiplyAccumulator multiplicand multiplier accumulator =
        accumulator + multiplicand * multiplier :=
    multiplyAccumulator_eq multiplicand multiplier accumulator
  simpa [multiplyState, hValue] using hBig

/-- The product increment is defined in the unbounded register-valued semantics. -/
theorem multiply_part_correct
    (multiplicand multiplier accumulator output : Nat) :
    accumulator + multiplicand * multiplier ∈
      runUntilHaltRegister multiplyMachine
        (multiplyState 0 multiplicand multiplier accumulator 0 output) 2 :=
  (runUntilHaltRegister_mem_iff_RegisterBigStep
    multiplyMachine
    (multiplyState 0 multiplicand multiplier accumulator 0 output)
    2 (accumulator + multiplicand * multiplier)).2
    (multiply_steps_result multiplicand multiplier accumulator output)

end AINew.Machine.CounterArithmetic
