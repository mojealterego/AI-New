import AINew.Machine.Counter

open AINew.Machine.Counter

/-!
# Counter-machine regression programs

These are executable Lean examples for three small counter-machine programs.
They test the actual counter-machine step and fuel evaluator, not the
independent Python oracle. They remain subject to the pinned Lean build.
-/


def counterIdentityMachine : CounterMachine (Fin 2) (Fin 6) where
  start := 0
  instruction := fun label =>
    if label = 0 then .zeroOrDecrement 0 3 1
    else if label = 1 then .increment 1 0
    else if label = 3 then .zeroOrDecrement 1 5 4
    else if label = 4 then .emit 3
    else .halt


def counterDoubleMachine : CounterMachine (Fin 2) (Fin 7) where
  start := 0
  instruction := fun label =>
    if label = 0 then .zeroOrDecrement 0 3 1
    else if label = 1 then .increment 1 0
    else if label = 3 then .zeroOrDecrement 1 6 4
    else if label = 4 then .emit 5
    else if label = 5 then .emit 3
    else .halt


def counterAdditionMachine : CounterMachine (Fin 3) (Fin 7) where
  start := 0
  instruction := fun label =>
    if label = 0 then .zeroOrDecrement 0 2 1
    else if label = 1 then .increment 2 0
    else if label = 2 then .zeroOrDecrement 1 4 3
    else if label = 3 then .increment 2 2
    else if label = 4 then .zeroOrDecrement 2 6 5
    else if label = 5 then .emit 4
    else .halt


universe u v

/-- Observe whether a bounded run stopped at a halt instruction. -/
def counterRunIsHalted {Counter : Type u} {Label : Type v} :
    RunResult Counter Label → Bool
  | .halted _ => true
  | .fuelExhausted _ => false

/-- Observe the output count retained by either bounded-run result. -/
def counterRunOutput {Counter : Type u} {Label : Type v} :
    RunResult Counter Label → Nat
  | .halted configuration => configuration.output
  | .fuelExhausted configuration => configuration.output

/-- Observe one counter in the configuration retained by either result. -/
def counterRunValue {Counter : Type u} {Label : Type v}
    (result : RunResult Counter Label) (counter : Counter) : Nat :=
  match result with
  | .halted configuration => configuration.counters counter
  | .fuelExhausted configuration => configuration.counters counter


def runCounterIdentity (input fuel : Nat) :=
  runFuel counterIdentityMachine fuel
    (initialConfiguration counterIdentityMachine 0 input)


def runCounterDouble (input fuel : Nat) :=
  runFuel counterDoubleMachine fuel
    (initialConfiguration counterDoubleMachine 0 input)


def runCounterAddition (left right fuel : Nat) :=
  runFuel counterAdditionMachine fuel
    { label := 0
      counters := fun counter =>
        if counter = 0 then left else if counter = 1 then right else 0
      output := 0 }


/-! ## Identity: output n -/

example : counterRunIsHalted (runCounterIdentity 0 2) = true := by
  rfl

example : counterRunOutput (runCounterIdentity 0 2) = 0 := by
  rfl

example : counterRunIsHalted (runCounterIdentity 1 6) = true := by
  rfl

example : counterRunOutput (runCounterIdentity 1 6) = 1 := by
  rfl

example : counterRunIsHalted (runCounterIdentity 3 14) = true := by
  rfl

example : counterRunOutput (runCounterIdentity 3 14) = 3 := by
  rfl

example : counterRunValue (runCounterIdentity 3 14) 0 = 0 := by
  rfl

example : counterRunValue (runCounterIdentity 3 14) 1 = 0 := by
  rfl

/-- One transition below the exact budget is fuel exhaustion, not a halt. -/
example : counterRunIsHalted (runCounterIdentity 1 5) = false := by
  rfl

example : counterRunOutput (runCounterIdentity 1 5) = 1 := by
  rfl


/-! ## Double: output 2n -/

example : counterRunIsHalted (runCounterDouble 0 2) = true := by
  rfl

example : counterRunOutput (runCounterDouble 0 2) = 0 := by
  rfl

example : counterRunIsHalted (runCounterDouble 1 7) = true := by
  rfl

example : counterRunOutput (runCounterDouble 1 7) = 2 := by
  rfl

example : counterRunIsHalted (runCounterDouble 3 17) = true := by
  rfl

example : counterRunOutput (runCounterDouble 3 17) = 6 := by
  rfl

example : counterRunValue (runCounterDouble 3 17) 0 = 0 := by
  rfl

example : counterRunValue (runCounterDouble 3 17) 1 = 0 := by
  rfl

example : counterRunIsHalted (runCounterDouble 1 6) = false := by
  rfl

example : counterRunOutput (runCounterDouble 1 6) = 2 := by
  rfl


/-! ## Addition: output left + right -/

example : counterRunIsHalted (runCounterAddition 0 0 3) = true := by
  rfl

example : counterRunOutput (runCounterAddition 0 0 3) = 0 := by
  rfl

example : counterRunIsHalted (runCounterAddition 1 2 15) = true := by
  rfl

example : counterRunOutput (runCounterAddition 1 2 15) = 3 := by
  rfl

example : counterRunIsHalted (runCounterAddition 3 2 23) = true := by
  rfl

example : counterRunOutput (runCounterAddition 3 2 23) = 5 := by
  rfl

example : counterRunValue (runCounterAddition 3 2 23) 0 = 0 := by
  rfl

example : counterRunValue (runCounterAddition 3 2 23) 1 = 0 := by
  rfl

example : counterRunValue (runCounterAddition 3 2 23) 2 = 0 := by
  rfl

/-- The addition program retains the full output but has not reached halt yet. -/
example : counterRunIsHalted (runCounterAddition 1 2 14) = false := by
  rfl

example : counterRunOutput (runCounterAddition 1 2 14) = 3 := by
  rfl


/-! ## Input initialization edge cases -/

example :
    (initialConfiguration counterIdentityMachine 1 4).label = 0 := by
  rfl

example :
    (initialConfiguration counterIdentityMachine 1 4).counters 0 = 0 := by
  rfl

example :
    (initialConfiguration counterIdentityMachine 1 4).counters 1 = 4 := by
  rfl

example :
    (initialConfiguration counterIdentityMachine 1 4).output = 0 := by
  rfl


/-! ## Addition with one zero input -/

example : counterRunIsHalted (runCounterAddition 0 3 15) = true := by
  rfl

example : counterRunOutput (runCounterAddition 0 3 15) = 3 := by
  rfl

example : counterRunIsHalted (runCounterAddition 3 0 15) = true := by
  rfl

example : counterRunOutput (runCounterAddition 3 0 15) = 3 := by
  rfl
