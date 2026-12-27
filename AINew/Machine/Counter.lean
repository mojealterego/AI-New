import Mathlib.Computability.StateTransition
import Mathlib.Data.Part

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

/-- A deterministic counter machine with one instruction per label. -/
structure CounterMachine (Counter : Type u) (Label : Type v) where
  start : Label
  instruction : Label → Instruction Counter Label

/-- Machine configuration: instruction label, counter store and output count. -/
structure Configuration (Counter : Type u) (Label : Type v) where
  label : Label
  counters : Counter → Nat
  output : Nat

/-- Result of a bounded run, retaining the final or current configuration. -/
inductive RunResult (Counter : Type u) (Label : Type v) where
  | halted (finalConfiguration : Configuration Counter Label)
  | fuelExhausted (currentConfiguration : Configuration Counter Label)

variable {Counter : Type u} {Label : Type v}

/-- Initial store: input is loaded into the designated input counter. -/
def initialConfiguration [DecidableEq Counter]
    (machine : CounterMachine Counter Label)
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

/-- A deterministic machine cannot produce two different successors in one step. -/
theorem step_deterministic [DecidableEq Counter]
    (machine : CounterMachine Counter Label)
    (configuration : Configuration Counter Label)
    {left right : Configuration Counter Label}
    (hLeft : step machine configuration = some left)
    (hRight : step machine configuration = some right) :
    left = right := by
  rw [hLeft] at hRight
  injection hRight

/-- A transition is absent exactly when the current instruction is halt. -/
theorem step_eq_none_iff_halt [DecidableEq Counter]
    (machine : CounterMachine Counter Label)
    (configuration : Configuration Counter Label) :
    step machine configuration = none ↔
      machine.instruction configuration.label = .halt := by
  cases hInstruction : machine.instruction configuration.label <;>
    simp [step, hInstruction]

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

/-- Unbounded machine evaluation. The result is defined exactly when the machine halts. -/
def runUntilHalt [DecidableEq Counter]
    (machine : CounterMachine Counter Label)
    (initial : Configuration Counter Label) : Part Nat :=
  (StateTransition.eval (step machine) initial).map Configuration.output

/-- Run a counter machine from an input-loaded initial configuration. -/
def runInput [DecidableEq Counter]
    (machine : CounterMachine Counter Label)
    (inputCounter : Counter) (input : Nat) : Part Nat :=
  runUntilHalt machine (initialConfiguration machine inputCounter input)

/-- At zero fuel, the evaluator recognizes an already-halted current label. -/
@[simp] theorem runFuel_zero_halted [DecidableEq Counter]
    (machine : CounterMachine Counter Label)
    (configuration : Configuration Counter Label)
    (hHalt : machine.instruction configuration.label = .halt) :
    runFuel machine 0 configuration = .halted configuration := by
  simp [runFuel, hHalt]

/-- With positive fuel, a halt instruction stops immediately without changing state. -/
@[simp] theorem runFuel_succ_halted [DecidableEq Counter]
    (machine : CounterMachine Counter Label)
    (configuration : Configuration Counter Label)
    (fuel : Nat)
    (hHalt : machine.instruction configuration.label = .halt) :
    runFuel machine (fuel + 1) configuration = .halted configuration := by
  simp [runFuel, step, hHalt]

/-- Exhausted zero fuel at a non-halt instruction is not reported as halt. -/
@[simp] theorem runFuel_zero_exhausted [DecidableEq Counter]
    (machine : CounterMachine Counter Label)
    (configuration : Configuration Counter Label)
    (hNotHalt : machine.instruction configuration.label ≠ .halt) :
    runFuel machine 0 configuration = .fuelExhausted configuration := by
  cases hInstruction : machine.instruction configuration.label with
  | increment counter next => rfl
  | zeroOrDecrement counter zeroBranch positiveBranch => rfl
  | emit next => rfl
  | halt => exact False.elim (hNotHalt hInstruction)



/-- A halted bounded result always points at an actual halt instruction. -/
theorem runFuel_halted_final_is_halt [DecidableEq Counter]
    (machine : CounterMachine Counter Label) :
    ∀ fuel configuration final,
      runFuel machine fuel configuration = .halted final →
      machine.instruction final.label = .halt := by
  intro fuel
  induction fuel with
  | zero =>
      intro configuration final h
      cases hInstruction : machine.instruction configuration.label with
      | halt =>
          have hEqual : configuration = final := by
            simpa [runFuel, hInstruction] using h
          rw [← hEqual]
          exact hInstruction
      | increment counter next =>
          simp [runFuel, hInstruction] at h
      | zeroOrDecrement counter zeroBranch positiveBranch =>
          simp [runFuel, hInstruction] at h
      | emit next =>
          simp [runFuel, hInstruction] at h
  | succ fuel ih =>
      intro configuration final h
      cases hStep : step machine configuration with
      | none =>
          have hEqual : configuration = final := by
            simpa [runFuel, hStep] using h
          have hHalt : machine.instruction configuration.label = .halt :=
            (step_eq_none_iff_halt machine configuration).mp hStep
          rw [← hEqual]
          exact hHalt
      | some next =>
          have hRun : runFuel machine fuel next = .halted final := by
            simpa [runFuel, hStep] using h
          exact ih next final hRun

/-- A fuel-exhausted result always points at a non-halt instruction. -/
theorem runFuel_exhausted_current_is_nonhalt [DecidableEq Counter]
    (machine : CounterMachine Counter Label) :
    ∀ fuel configuration current,
      runFuel machine fuel configuration = .fuelExhausted current →
      machine.instruction current.label ≠ .halt := by
  intro fuel
  induction fuel with
  | zero =>
      intro configuration current h
      cases hInstruction : machine.instruction configuration.label with
      | halt =>
          simp [runFuel, hInstruction] at h
      | increment counter next =>
          have hEqual : configuration = current := by
            simpa [runFuel, hInstruction] using h
          rw [← hEqual]
          simp [hInstruction]
      | zeroOrDecrement counter zeroBranch positiveBranch =>
          have hEqual : configuration = current := by
            simpa [runFuel, hInstruction] using h
          rw [← hEqual]
          simp [hInstruction]
      | emit next =>
          have hEqual : configuration = current := by
            simpa [runFuel, hInstruction] using h
          rw [← hEqual]
          simp [hInstruction]
  | succ fuel ih =>
      intro configuration current h
      cases hStep : step machine configuration with
      | none =>
          simp [runFuel, hStep] at h
      | some next =>
          have hRun : runFuel machine fuel next = .fuelExhausted current := by
            simpa [runFuel, hStep] using h
          exact ih next current hRun


/-- Adding one unit of fuel preserves a run that has already halted. -/
theorem runFuel_halted_mono [DecidableEq Counter]
    (machine : CounterMachine Counter Label) :
    ∀ fuel configuration final,
      runFuel machine fuel configuration = .halted final →
      runFuel machine (fuel + 1) configuration = .halted final := by
  intro fuel
  induction fuel with
  | zero =>
      intro configuration final h
      cases hInstruction : machine.instruction configuration.label with
      | halt =>
          simp [runFuel, hInstruction] at h
          cases h
          simp [runFuel, hInstruction]
      | increment counter next =>
          simp [runFuel, hInstruction] at h
      | zeroOrDecrement counter zeroBranch positiveBranch =>
          simp [runFuel, hInstruction] at h
      | emit next =>
          simp [runFuel, hInstruction] at h
  | succ fuel ih =>
      intro configuration final h
      cases hStep : step machine configuration with
      | none =>
          simp [runFuel, hStep] at h
          cases h
          simp [runFuel, hStep]
      | some next =>
          have hRun : runFuel machine fuel next = .halted final := by
            simpa [runFuel, hStep] using h
          simpa [runFuel, hStep] using ih next final hRun


/-- Any larger fuel budget preserves the same final configuration after halt. -/
theorem runFuel_halted_mono_add [DecidableEq Counter]
    (machine : CounterMachine Counter Label) :
    ∀ fuel extra configuration final,
      runFuel machine fuel configuration = .halted final →
      runFuel machine (fuel + extra) configuration = .halted final := by
  intro fuel extra
  induction extra with
  | zero =>
      intro configuration final h
      simpa using h
  | succ extra ih =>
      intro configuration final h
      have hExtended :
          runFuel machine (fuel + extra) configuration = .halted final :=
        ih configuration final h
      have hNext :
          runFuel machine ((fuel + extra) + 1) configuration = .halted final :=
        runFuel_halted_mono machine (fuel + extra) configuration final hExtended
      simpa [Nat.add_succ] using hNext



/--
A bounded halted execution is a finite terminating execution of the
unbounded StateTransition evaluator.
-/
theorem runFuel_halted_mem_eval [DecidableEq Counter]
    (machine : CounterMachine Counter Label) :
    ∀ fuel initial final,
      runFuel machine fuel initial = .halted final →
      final ∈ StateTransition.eval (step machine) initial := by
  intro fuel
  induction fuel with
  | zero =>
      intro initial final hRun
      cases hInstruction : machine.instruction initial.label with
      | halt =>
          have hEqual : initial = final := by
            simpa [runFuel, hInstruction] using hRun
          cases hEqual
          apply StateTransition.mem_eval.mpr
          exact ⟨ReflTransGen.refl, by simp [step, hInstruction]⟩
      | increment counter next =>
          simp [runFuel, hInstruction] at hRun
      | zeroOrDecrement counter zeroBranch positiveBranch =>
          simp [runFuel, hInstruction] at hRun
      | emit next =>
          simp [runFuel, hInstruction] at hRun
  | succ fuel ih =>
      intro initial final hRun
      cases hStep : step machine initial with
      | none =>
          have hEqual : initial = final := by
            simpa [runFuel, hStep] using hRun
          cases hEqual
          exact StateTransition.mem_eval.mpr ⟨ReflTransGen.refl, hStep⟩
      | some next =>
          have hRecursive : runFuel machine fuel next = .halted final := by
            simpa [runFuel, hStep] using hRun
          have hEval := ih next final hRecursive
          rcases StateTransition.mem_eval.mp hEval with ⟨hReach, hTerminal⟩
          have hEdge : next ∈ step machine initial := by
            rw [hStep]
            simp
          exact StateTransition.mem_eval.mpr
            ⟨ReflTransGen.head hEdge hReach, hTerminal⟩

/--
Every value of the unbounded evaluator is reached by some finite fuel budget.
This is the converse of runFuel_halted_mem_eval.
-/
theorem eval_mem_runFuel_halted [DecidableEq Counter]
    (machine : CounterMachine Counter Label)
    {initial final : Configuration Counter Label}
    (hEval : final ∈ StateTransition.eval (step machine) initial) :
    ∃ fuel, runFuel machine fuel initial = .halted final := by
  refine StateTransition.evalInduction hEval ?_
  intro current hCurrent ih
  cases hStep : step machine current with
  | none =>
      have hReach := (StateTransition.mem_eval.mp hCurrent).1
      rcases ReflTransGen.cases_head hReach with hSame | ⟨next, hEdge, _hRest⟩
      · subst final
        exact ⟨0, by
          simp [runFuel, (step_eq_none_iff_halt machine current).mp hStep]⟩
      · have : False := by simpa [hStep] using hEdge
        exact this.elim
  | some next =>
      obtain ⟨fuel, hRun⟩ := ih next hStep
      exact ⟨fuel + 1, by simp [runFuel, hStep, hRun]⟩

/--
Membership in the unbounded output function is equivalent to a bounded
execution reaching a halted configuration with that exact output.
-/
theorem runUntilHalt_mem_iff_runFuel_halted [DecidableEq Counter]
    (machine : CounterMachine Counter Label)
    (initial : Configuration Counter Label)
    (output : Nat) :
    output ∈ runUntilHalt machine initial ↔
      ∃ fuel final,
        runFuel machine fuel initial = .halted final ∧ final.output = output := by
  change output ∈
    (StateTransition.eval (step machine) initial).map Configuration.output ↔ _
  constructor
  · intro hOutput
    rcases (Part.mem_map_iff Configuration.output).1 hOutput with
      ⟨final, hEval, hValue⟩
    obtain ⟨fuel, hRun⟩ :=
      eval_mem_runFuel_halted machine hEval
    exact ⟨fuel, final, hRun, hValue⟩
  · rintro ⟨fuel, final, hRun, hValue⟩
    apply (Part.mem_map_iff Configuration.output).2
    exact ⟨final, runFuel_halted_mem_eval machine fuel initial final hRun, hValue⟩

end AINew.Machine.Counter
