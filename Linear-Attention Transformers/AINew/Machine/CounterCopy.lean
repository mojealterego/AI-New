import AINew.Machine.CounterBigStep
import AINew.Machine.CounterCompositionLoop

/-!
# Verified register-copy macro

The macro copies a source counter into a destination counter while preserving
the source, adding to (rather than overwriting) the destination, clearing its
scratch counter, and preserving the global Emit count.

The first loop decrements the source while incrementing destination and
scratch. The second loop restores the source from scratch. Every iteration is
a real counter-machine transition; no primitive copy instruction is assumed.
-/

namespace AINew.Machine.CounterCopy

open AINew.Machine.Counter
open AINew.Machine.CounterCompositionLoop

/-- A fixed three-register machine implementing additive, source-preserving copy. -/
def copyMachine : CounterMachine (Fin 3) (Fin 6) where
  start := 0
  instruction := fun label =>
    if label = 0 then .zeroOrDecrement 0 3 1
    else if label = 1 then .increment 1 2
    else if label = 2 then .increment 2 0
    else if label = 3 then .zeroOrDecrement 2 5 4
    else if label = 4 then .increment 0 3
    else .halt

/--
Canonical copy state:
- counter 0: source;
- counter 1: destination;
- counter 2: scratch;
- labels 0–5: copy/decrement/restore/finish controller.
-/
def copyState (label : Fin 6)
    (source destination scratch output : Nat) :
    Configuration (Fin 3) (Fin 6) where
  label := label
  counters := fun counter =>
    if counter = 0 then source
    else if counter = 1 then destination
    else scratch
  output := output

/-- Positive source test: consume one unit and enter the destination increment. -/
theorem copy_test_positive (source destination scratch output : Nat) :
    step copyMachine (copyState 0 (source + 1) destination scratch output) =
      some (copyState 1 source destination scratch output) := by
  simp [step, copyMachine, copyState]

/-- Add one to the destination and continue to the scratch increment. -/
theorem copy_increment_destination (source destination scratch output : Nat) :
    step copyMachine (copyState 1 source destination scratch output) =
      some (copyState 2 source (destination + 1) scratch output) := by
  simp [step, copyMachine, copyState]

/-- Add one to scratch and return to the source test. -/
theorem copy_increment_scratch (source destination scratch output : Nat) :
    step copyMachine (copyState 2 source destination scratch output) =
      some (copyState 0 source destination (scratch + 1) output) := by
  simp [step, copyMachine, copyState]

/-- A zero source exits the copy loop and enters source restoration. -/
theorem copy_test_zero (destination scratch output : Nat) :
    step copyMachine (copyState 0 0 destination scratch output) =
      some (copyState 3 0 destination scratch output) := by
  simp [step, copyMachine, copyState]

/-- Positive scratch consumes one unit and enters the source restoration increment. -/
theorem copy_restore_test_positive (source destination scratch output : Nat) :
    step copyMachine (copyState 3 source destination (scratch + 1) output) =
      some (copyState 4 source destination scratch output) := by
  simp [step, copyMachine, copyState]

/-- Restore one unit to the source and return to the scratch test. -/
theorem copy_restore_increment_source (source destination scratch output : Nat) :
    step copyMachine (copyState 4 source destination scratch output) =
      some (copyState 3 (source + 1) destination scratch output) := by
  simp [step, copyMachine, copyState]

/-- Empty scratch terminates the copy macro. -/
theorem copy_restore_test_zero (source destination output : Nat) :
    step copyMachine (copyState 3 source destination 0 output) =
      some (copyState 5 source destination 0 output) := by
  simp [step, copyMachine, copyState]

/-- First phase: transfer source into destination and scratch in exactly 3*n+1 steps. -/
theorem copy_forward_steps (n destination scratch output : Nat) :
    Steps copyMachine (3 * n + 1)
      (copyState 0 n destination scratch output)
      (copyState 3 0 (destination + n) (scratch + n) output) := by
  induction n generalizing destination scratch with
  | zero =>
      simpa using
        (Steps.tail (copy_test_zero destination scratch output)
          (Steps.refl (copyState 3 0 destination scratch output)))
  | succ n ih =>
      have hFirst := copy_test_positive n destination scratch output
      have hSecond := copy_increment_destination n destination scratch output
      have hThird := copy_increment_scratch n (destination + 1) scratch output
      have hRest := ih (destination + 1) (scratch + 1)
      have hTrace :=
        Steps.tail hFirst (Steps.tail hSecond (Steps.tail hThird hRest))
      have hFuel : 3 * (n + 1) + 1 = ((3 * n + 1) + 3) := by omega
      have hDestination : (destination + 1) + n = destination + (n + 1) := by omega
      have hScratch : (scratch + 1) + n = scratch + (n + 1) := by omega
      simpa [hFuel, hDestination, hScratch, Nat.add_assoc] using hTrace

/-- Restore phase: move all scratch units back to source in exactly 2*n+1 steps. -/
theorem copy_restore_steps (n source destination output : Nat) :
    Steps copyMachine (2 * n + 1)
      (copyState 3 source destination n output)
      (copyState 5 (source + n) destination 0 output) := by
  induction n generalizing source destination with
  | zero =>
      simpa using
        (Steps.tail (copy_restore_test_zero source destination output)
          (Steps.refl (copyState 5 source destination 0 output)))
  | succ n ih =>
      have hFirst := copy_restore_test_positive source destination n output
      have hSecond := copy_restore_increment_source source destination n output
      have hRest := ih (source + 1) destination
      have hTrace := Steps.tail hFirst (Steps.tail hSecond hRest)
      have hFuel : 2 * (n + 1) + 1 = ((2 * n + 1) + 2) := by omega
      have hSource : (source + 1) + n = source + (n + 1) := by omega
      simpa [hFuel, hSource, Nat.add_assoc] using hTrace

/--
Restore all units except the final zero-test. The endpoint remains at label 3,
with scratch zero, so exactly one further transition is required to halt.
-/
theorem copy_restore_prefix_steps (n source destination output : Nat) :
    Steps copyMachine (2 * n)
      (copyState 3 source destination n output)
      (copyState 3 (source + n) destination 0 output) := by
  induction n generalizing source destination with
  | zero =>
      simpa using
        (Steps.refl (copyState 3 source destination 0 output))
  | succ n ih =>
      have hFirst := copy_restore_test_positive source destination n output
      have hSecond := copy_restore_increment_source source destination n output
      have hRest := ih (source + 1) destination
      have hTrace := Steps.tail hFirst (Steps.tail hSecond hRest)
      have hFuel : 2 * (n + 1) = ((2 * n) + 2) := by omega
      have hSource : (source + 1) + n = source + (n + 1) := by omega
      simpa [hFuel, hSource, Nat.add_assoc] using hTrace

/-- Complete source-preserving copy trace, with exact cost 5*n+2. -/
theorem copy_steps (n destination output : Nat) :
    Steps copyMachine (5 * n + 2)
      (copyState 0 n destination 0 output)
      (copyState 5 n (destination + n) 0 output) := by
  have hForward := copy_forward_steps n destination 0 output
  have hRestore := copy_restore_steps n 0 (destination + n) output
  have hCombined := Steps.append hForward hRestore
  have hFuel : (3 * n + 1) + (2 * n + 1) = 5 * n + 2 := by omega
  simpa [hFuel, Nat.add_assoc] using hCombined

/-- The exact copy budget halts at the state with preserved source and cleared scratch. -/
theorem runFuel_copy_exact (n destination output : Nat) :
    runFuel copyMachine (5 * n + 2) (copyState 0 n destination 0 output) =
      .halted (copyState 5 n (destination + n) 0 output) := by
  rw [runFuel_of_steps copyMachine (5 * n + 2)
    (copyState 0 n destination 0 output)
    (copyState 5 n (destination + n) 0 output)
    (copy_steps n destination output)]
  simp [runFuel, copyMachine]

/-- One step less reaches the final zero-test, but does not execute it. -/
theorem runFuel_copy_one_short (n destination output : Nat) :
    runFuel copyMachine (5 * n + 1) (copyState 0 n destination 0 output) =
      .fuelExhausted (copyState 3 n (destination + n) 0 output) := by
  have hForward := copy_forward_steps n destination 0 output
  have hRestorePrefix := copy_restore_prefix_steps n 0 (destination + n) output
  have hCombined := Steps.append hForward hRestorePrefix
  have hFuel : (3 * n + 1) + (2 * n) = 5 * n + 1 := by omega
  have hTrace :
      Steps copyMachine (5 * n + 1)
        (copyState 0 n destination 0 output)
        (copyState 3 n (destination + n) 0 output) := by
    simpa [hFuel, Nat.add_assoc] using hCombined
  rw [runFuel_of_steps copyMachine (5 * n + 1)
    (copyState 0 n destination 0 output)
    (copyState 3 n (destination + n) 0 output) hTrace]
  simp [runFuel, copyMachine]

/-- The copy macro has a register-valued big-step result equal to destination+n. -/
theorem copy_register_bigStep (n destination output : Nat) :
    RegisterBigStep copyMachine 1
      (copyState 0 n destination 0 output) (destination + n) := by
  have hRun := runFuel_copy_exact n destination output
  simpa [copyState] using
    (runFuel_halted_to_RegisterBigStep copyMachine 1
      (5 * n + 2) (copyState 0 n destination 0 output)
      (copyState 5 n (destination + n) 0 output) hRun)

/-- The additive destination value is observable in the unbounded register semantics. -/
theorem copy_register_part_correct (n destination output : Nat) :
    destination + n ∈
      runUntilHaltRegister copyMachine
        (copyState 0 n destination 0 output) 1 :=
  (runUntilHaltRegister_mem_iff_RegisterBigStep
    copyMachine (copyState 0 n destination 0 output) 1
    (destination + n)).2 (copy_register_bigStep n destination output)

end AINew.Machine.CounterCopy
