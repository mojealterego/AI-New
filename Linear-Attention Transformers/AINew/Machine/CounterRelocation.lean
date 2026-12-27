import AINew.Machine.Counter

/-!
# Disjoint relocation of counter-machine fragments

A fragment can be moved into a fresh namespace by wrapping every original
counter and label in Option.some. The none slots are reserved for the
surrounding compiler/linker. The lifted machine halts on the outside label,
and the lifted configuration initializes the outside counter to zero.

This is the semantic foundation for composing finite machine fragments
without colliding counter or label identifiers.
-/

namespace AINew.Machine.CounterRelocation

open AINew.Machine.Counter

universe u v

/-- Move every instruction target and counter into the some namespace. -/
def liftInstruction {Counter : Type u} {Label : Type v} :
    Instruction Counter Label → Instruction (Option Counter) (Option Label)
  | .increment counter next =>
      .increment (some counter) (some next)
  | .zeroOrDecrement counter zeroBranch positiveBranch =>
      .zeroOrDecrement (some counter) (some zeroBranch) (some positiveBranch)
  | .emit next =>
      .emit (some next)
  | .halt =>
      .halt

/-- Embed a machine into the some part of a larger label namespace. -/
def liftMachine [DecidableEq Counter]
    (machine : CounterMachine Counter Label) :
    CounterMachine (Option Counter) (Option Label) where
  start := some machine.start
  instruction
    | none => .halt
    | some label => liftInstruction (machine.instruction label)

/-- Embed a configuration and leave the reserved outside counter at zero. -/
def liftConfiguration
    (configuration : Configuration Counter Label) :
    Configuration (Option Counter) (Option Label) where
  label := some configuration.label
  counters
    | none => 0
    | some counter => configuration.counters counter
  output := configuration.output

/-- Relocate either result constructor without changing its status. -/
def liftRunResult :
    RunResult Counter Label →
      RunResult (Option Counter) (Option Label)
  | .halted final => .halted (liftConfiguration final)
  | .fuelExhausted current => .fuelExhausted (liftConfiguration current)

/-- The reserved outside label is terminal. -/
@[simp] theorem liftMachine_none_halts [DecidableEq Counter]
    (machine : CounterMachine Counter Label) :
    (liftMachine machine).instruction none = .halt := rfl

/-- The reserved outside counter is always initialized to zero. -/
@[simp] theorem liftConfiguration_none_counter
    (configuration : Configuration Counter Label) :
    (liftConfiguration configuration).counters none = 0 := rfl

/-- One step commutes exactly with lifting the machine and its configuration. -/
theorem step_lift [DecidableEq Counter]
    (machine : CounterMachine Counter Label)
    (configuration : Configuration Counter Label) :
    step (liftMachine machine) (liftConfiguration configuration) =
      Option.map liftConfiguration (step machine configuration) := by
  cases hInstruction : machine.instruction configuration.label with
  | increment counter next =>
      ext current <;> cases current <;>
        simp [step, liftMachine, liftConfiguration, liftInstruction, hInstruction]
  | zeroOrDecrement counter zeroBranch positiveBranch =>
      by_cases hZero : configuration.counters counter = 0
      · ext current <;> cases current <;>
          simp [step, liftMachine, liftConfiguration, liftInstruction,
            hInstruction, hZero]
      · ext current <;> cases current <;>
          simp [step, liftMachine, liftConfiguration, liftInstruction,
            hInstruction, hZero]
  | emit next =>
      ext current <;> cases current <;>
        simp [step, liftMachine, liftConfiguration, liftInstruction, hInstruction]
  | halt =>
      simp [step, liftMachine, liftConfiguration, liftInstruction, hInstruction]

/-- Fuel-bounded execution is invariant under disjoint namespace relocation. -/
theorem runFuel_lift [DecidableEq Counter]
    (machine : CounterMachine Counter Label) :
    ∀ fuel configuration,
      runFuel (liftMachine machine) fuel (liftConfiguration configuration) =
        liftRunResult (runFuel machine fuel configuration) := by
  intro fuel
  induction fuel with
  | zero =>
      intro configuration
      cases hInstruction : machine.instruction configuration.label <;>
        simp [runFuel, liftMachine, liftConfiguration, liftInstruction,
          liftRunResult, hInstruction]
  | succ fuel ih =>
      intro configuration
      simp only [runFuel, step_lift]
      cases hStep : step machine configuration with
      | none =>
          simp [hStep, runFuel, liftRunResult]
      | some next =>
          simpa [hStep, runFuel, liftRunResult] using ih next

end AINew.Machine.CounterRelocation
