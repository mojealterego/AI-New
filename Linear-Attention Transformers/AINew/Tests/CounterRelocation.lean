import AINew.Machine.CounterRelocation

open AINew.Machine.Counter
open AINew.Machine.CounterRelocation

/-!
# Counter fragment relocation contracts

These compile-time examples expose the namespace-isolation invariants and
theorems to the default AINew verification target.
-/

example (machine : CounterMachine Nat Nat) :
    (liftMachine machine).instruction none = .halt :=
  liftMachine_none_halts machine

example (configuration : Configuration Nat Nat) :
    (liftConfiguration configuration).counters none = 0 :=
  liftConfiguration_none_counter configuration

example (machine : CounterMachine Nat Nat)
    (configuration : Configuration Nat Nat) :
    step (liftMachine machine) (liftConfiguration configuration) =
      Option.map liftConfiguration (step machine configuration) :=
  step_lift machine configuration

example (machine : CounterMachine Nat Nat)
    (fuel : Nat) (configuration : Configuration Nat Nat) :
    runFuel (liftMachine machine) fuel (liftConfiguration configuration) =
      liftRunResult (runFuel machine fuel configuration) :=
  runFuel_lift machine fuel configuration
