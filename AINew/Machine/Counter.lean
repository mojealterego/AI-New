/-!
# Counter-machine semantics

A counter machine is the intermediate abstract machine used by the paper's
simulation theorem. This module defines its instructions, configurations,
single-step transition relation and fuel-bounded evaluator.

The evaluator distinguishes a halted machine from a computation whose fuel
was exhausted. Fuel exhaustion is not evidence of nontermination.
-/

namespace AINew.Machine.Counter

universe u v

/-- One instruction at a machine label. -/
inductive Instruction (Counter : Type u) (Label : Type v) where
  | increment (counter : Counter) (next : Label)
  | zeroOrDecrement (counter : Counter) (zeroBranch positiveBranch : Label)
  | emit (next : Label)
  | halt
  deriving Repr

/-- A deterministic counter machine with one instruction per label. -/
structure CounterMachine (Counter : Type u) (Label : Type v) where
  start : Label
  instruction : Label → Instruction Counter Label

/-- Machine configuration: instruction label, counter store and output count. -/
structure Configuration (Counter : Type u) (Label : Type v) where
  label : Label
  counters : Counter → Nat
  output : Nat
  deriving Repr

/-- Result of a bounded run, retaining the final or current configuration. -/
inductive RunResult (Counter : Type u) (Label : Type v) where
  | halted (finalConfiguration : Configuration Counter Label)
  | fuelExhausted (currentConfiguration : Configuration Counter Label)
  deriving Repr

variable {Counter : Type u} {Label : Type v}

/-- Initial store: input is loaded into the designated input counter. -/
def initialConfiguration (machine : CounterMachine Counter Label)
    (inputCounter : Counter) (input : Nat) : Configuration Counter Label :=
  { label := machine.start
    counters := fun counter => if counter = inputCounter then input else 0
    output := 0 }

/-- Execute exactly one machine instruction; none represents halt. -/
def step [DecidableEq Counter]
    (machine : CounterMachine Counter Label)
    (configuration : Configuration Counter Label) :
    Option (Configuration Counter Label) :=
  match machine.instruction configuration.label with
  | .increment counter next =>
      some
        { configuration with
          label := next
          counters := fun current =>
            if current = counter then configuration.counters current + 1
            else configuration.counters current }
  | .zeroOrDecrement counter zeroBranch positiveBranch =>
      if configuration.counters counter = 0 then
        some { configuration with label := zeroBranch }
      else
        some
          { configuration with
            label := positiveBranch
            counters := fun current =>
              if current = counter then configuration.counters current - 1
              else configuration.counters current }
  | .emit next =>
      some
        { configuration with
          label := next
          output := configuration.output + 1 }
  | .halt => none

/--
Run for at most fuel machine transitions.

At zero fuel the current instruction is inspected: an already-halted
configuration is reported as halted, otherwise the evaluator reports
fuelExhausted without taking a transition.
-/
def runFuel [DecidableEq Counter]
    (machine : CounterMachine Counter Label) :
    Nat → Configuration Counter Label → RunResult Counter Label
  | 0, configuration =>
      match machine.instruction configuration.label with
      | .halt => .halted configuration
      | _ => .fuelExhausted configuration
  | fuel + 1, configuration =>
      match step machine configuration with
      | none => .halted configuration
      | some next => runFuel machine fuel next

end AINew.Machine.Counter
