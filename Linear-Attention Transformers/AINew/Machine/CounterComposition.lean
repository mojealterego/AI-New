import AINew.Machine.Counter

/-!
# Linking two disjoint counter-machine fragments

The linked machine executes the first fragment, then transfers the value in
its designated result counter into the second fragment's designated input
counter. Counter spaces are disjoint by Sum tags; label spaces and the
transfer controller are disjoint by CompositionLabel constructors.

The transfer consumes one unit from the first result counter and increments
the second input counter. The first halt label is retained as the return
address, so a single transfer instruction can implement the complete loop.

The output field is global and additive across both fragments. Structural
program compilers must use result counters rather than Emit when composing
partial-recursive values.
-/

namespace AINew.Machine.CounterComposition

open AINew.Machine.Counter

universe u v w x

/-- Labels of the linked machine: first block, second block, and transfer return sites. -/
inductive CompositionLabel (FirstLabel : Type u) (SecondLabel : Type v) where
  | first (label : FirstLabel)
  | second (label : SecondLabel)
  | transfer (returnLabel : FirstLabel)
  deriving DecidableEq

/-- A linked machine configuration with disjoint counter stores. -/
def linkedConfiguration
    (label : CompositionLabel FirstLabel SecondLabel)
    (firstCounters : FirstCounter → Nat)
    (secondCounters : SecondCounter → Nat)
    (output : Nat) :
    Configuration (Sum FirstCounter SecondCounter)
      (CompositionLabel FirstLabel SecondLabel) where
  label := label
  counters := Sum.elim firstCounters secondCounters
  output := output
where
  FirstCounter : Type w
  SecondCounter : Type x
  FirstLabel : Type u
  SecondLabel : Type v

/-- Link two fragments and transfer firstResult into secondInput at the boundary. -/
def composeMachine
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter) :
    CounterMachine (Sum FirstCounter SecondCounter)
      (CompositionLabel FirstLabel SecondLabel) where
  start := .first first.start
  instruction
    | .first label =>
        match first.instruction label with
        | .increment counter next =>
            .increment (.inl counter) (.first next)
        | .zeroOrDecrement counter zeroBranch positiveBranch =>
            .zeroOrDecrement (.inl counter) (.first zeroBranch) (.first positiveBranch)
        | .emit next =>
            .emit (.first next)
        | .halt =>
            .zeroOrDecrement (.inl firstResult) (.second second.start) (.transfer label)
    | .second label =>
        match second.instruction label with
        | .increment counter next =>
            .increment (.inr counter) (.second next)
        | .zeroOrDecrement counter zeroBranch positiveBranch =>
            .zeroOrDecrement (.inr counter) (.second zeroBranch) (.second positiveBranch)
        | .emit next =>
            .emit (.second next)
        | .halt =>
            .halt
    | .transfer returnLabel =>
        .increment (.inr secondInput) (.first returnLabel)

/-- The first block's halt becomes the first transfer test. -/
theorem step_first_halt_zero
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (haltLabel : FirstLabel)
    (firstCounters : FirstCounter → Nat)
    (secondCounters : SecondCounter → Nat)
    (output : Nat)
    (hZero : firstCounters firstResult = 0)
    (hHalt : first.instruction haltLabel = .halt) :
    step (composeMachine first second firstResult secondInput)
      (linkedConfiguration (.first haltLabel) firstCounters secondCounters output) =
      some (linkedConfiguration (.second second.start)
        firstCounters secondCounters output) := by
  simp [step, composeMachine, linkedConfiguration, hHalt, hZero]

/-- A positive first result is decremented before entering the transfer controller. -/
theorem step_first_halt_positive
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (haltLabel : FirstLabel)
    (firstCounters : FirstCounter → Nat)
    (secondCounters : SecondCounter → Nat)
    (output : Nat)
    (hPositive : firstCounters firstResult ≠ 0)
    (hHalt : first.instruction haltLabel = .halt) :
    step (composeMachine first second firstResult secondInput)
      (linkedConfiguration (.first haltLabel) firstCounters secondCounters output) =
      some (linkedConfiguration (.transfer haltLabel)
        (fun counter =>
          if counter = firstResult then firstCounters counter - 1
          else firstCounters counter)
        secondCounters output) := by
  simp [step, composeMachine, linkedConfiguration, hHalt, hPositive]

/-- The transfer controller increments the second input and returns to the first halt site. -/
theorem step_transfer
    [DecidableEq FirstCounter] [DecidableEq SecondCounter]
    (first : CounterMachine FirstCounter FirstLabel)
    (second : CounterMachine SecondCounter SecondLabel)
    (firstResult : FirstCounter)
    (secondInput : SecondCounter)
    (returnLabel : FirstLabel)
    (firstCounters : FirstCounter → Nat)
    (secondCounters : SecondCounter → Nat)
    (output : Nat) :
    step (composeMachine first second firstResult secondInput)
      (linkedConfiguration (.transfer returnLabel) firstCounters secondCounters output) =
      some (linkedConfiguration (.first returnLabel) firstCounters
        (fun counter =>
          if counter = secondInput then secondCounters counter + 1
          else secondCounters counter)
        output) := by
  simp [step, composeMachine, linkedConfiguration]

/-- The linked machine preserves the original two counter namespaces. -/
@[simp] theorem linked_first_counter
    (firstCounters : FirstCounter → Nat)
    (secondCounters : SecondCounter → Nat)
    (counter : FirstCounter) :
    (linkedConfiguration label firstCounters secondCounters output).counters (.inl counter) =
      firstCounters counter := rfl
where
  label : CompositionLabel FirstLabel SecondLabel := .first default
  output : Nat := 0

/-- The linked machine preserves the second counter namespace. -/
@[simp] theorem linked_second_counter
    (firstCounters : FirstCounter → Nat)
    (secondCounters : SecondCounter → Nat)
    (counter : SecondCounter) :
    (linkedConfiguration label firstCounters secondCounters output).counters (.inr counter) =
      secondCounters counter := rfl
where
  label : CompositionLabel FirstLabel SecondLabel := .second default
  output : Nat := 0

end AINew.Machine.CounterComposition
