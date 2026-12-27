import AINew.Machine.CounterComposition

open AINew.Machine.Counter
open AINew.Machine.CounterComposition

/-!
# Sequential machine-linker regression examples

The examples verify that first/second labels are separately tagged, that
first-block halt is rewritten into the transfer controller, and that the
controller increments only the designated second input register.
-/

def compositionFirstHaltMachine : CounterMachine Nat Nat where
  start := 0
  instruction := fun _ => .halt

def compositionSecondHaltMachine : CounterMachine Nat Nat where
  start := 0
  instruction := fun _ => .halt


def compositionIncrementMachine : CounterMachine Nat Nat where
  start := 0
  instruction
    | 0 => .increment 0 1
    | _ => .halt

example :
    (initialCompositionConfiguration compositionFirstHaltMachine compositionSecondHaltMachine 0 7).counters (.inl 0) = 7 := rfl

example :
    (initialCompositionConfiguration compositionFirstHaltMachine compositionSecondHaltMachine 0 7).counters (.inr 0) = 0 := rfl

example :
    (composeMachine compositionFirstHaltMachine compositionSecondHaltMachine 0 0)
      .instruction (.first 0) =
        .zeroOrDecrement (.inl 0) (.second 0) (.transfer 0) := rfl

example :
    (composeMachine compositionFirstHaltMachine compositionSecondHaltMachine 0 0)
      .instruction (.transfer 0) =
        .increment (.inr 0) (.first 0) := rfl

example :
    (composeMachine compositionFirstHaltMachine compositionSecondHaltMachine 0 0)
      .instruction (.second 0) = .halt := rfl

example :
    step
      (composeMachine compositionFirstHaltMachine compositionSecondHaltMachine 0 0)
      (linkedConfiguration (.first 0) (fun _ => 0) (fun _ => 0) 0) =
      some (linkedConfiguration (.second 0) (fun _ => 0) (fun _ => 0) 0) := by
  apply step_first_halt_zero
  · rfl
  · rfl

example :
    step
      (composeMachine compositionFirstHaltMachine compositionSecondHaltMachine 0 0)
      (linkedConfiguration (.first 0) (fun _ => 3) (fun _ => 5) 7) =
      some (linkedConfiguration (.transfer 0) (fun _ => 2) (fun _ => 5) 7) := by
  apply step_first_halt_positive
  · decide
  · rfl

example :
    step
      (composeMachine compositionFirstHaltMachine compositionSecondHaltMachine 0 0)
      (linkedConfiguration (.transfer 0) (fun _ => 2) (fun _ => 5) 7) =
      some (linkedConfiguration (.first 0) (fun _ => 2) (fun _ => 6) 7) := by
  apply step_transfer


example :
    step
      (composeMachine compositionIncrementMachine compositionSecondHaltMachine 0 0)
      (embedFirstConfiguration (fun _ => 0)
        { label := 0, counters := fun _ => 0, output := 0 }) =
      Option.map (embedFirstConfiguration (fun _ => 0))
        (step compositionIncrementMachine
          { label := 0, counters := fun _ => 0, output := 0 }) := by
  apply step_first_fragment
  rfl

example :
    step
      (composeMachine compositionFirstHaltMachine compositionSecondHaltMachine 0 0)
      (embedSecondConfiguration (fun _ => 0)
        { label := 0, counters := fun _ => 0, output := 0 }) =
      Option.map (embedSecondConfiguration (fun _ => 0))
        (step compositionSecondHaltMachine
          { label := 0, counters := fun _ => 0, output := 0 }) := by
  apply step_second_fragment
