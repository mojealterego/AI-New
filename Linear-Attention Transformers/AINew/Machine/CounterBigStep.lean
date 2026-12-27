import AINew.Machine.Counter

/-!
# Big-step semantics and operational divergence for counter machines

The big-step relation records finite terminating computations. Divergence is
defined operationally by fuel exhaustion at every finite budget. The main
theorems connect both notions to the existing StateTransition.eval-based
Part-valued output semantics, in both directions.
-/

namespace AINew.Machine.Counter

universe u v

variable {Counter : Type u} {Label : Type v}

/-- A finite terminating computation of a counter machine. -/
inductive BigStep [DecidableEq Counter]
    (machine : CounterMachine Counter Label) :
    Configuration Counter Label → Nat → Prop
  | halt {configuration : Configuration Counter Label}
      (hHalt : machine.instruction configuration.label = .halt) :
      BigStep machine configuration configuration.output
  | step {configuration next : Configuration Counter Label}
      {output : Nat}
      (hStep : step machine configuration = some next)
      (hRest : BigStep machine next output) :
      BigStep machine configuration output

/--
A machine diverges from an initial configuration when every finite fuel
budget ends at a non-halt configuration. Since step = none iff the
instruction is halt, no nonterminal configuration is stuck.
-/
def Diverges [DecidableEq Counter]
    (machine : CounterMachine Counter Label)
    (initial : Configuration Counter Label) : Prop :=
  ∀ fuel, ∃ current,
    runFuel machine fuel initial = .fuelExhausted current

/-- Big-step termination yields a bounded run with exactly the same output. -/
theorem BigStep.to_runFuel [DecidableEq Counter]
    {machine : CounterMachine Counter Label}
    {initial : Configuration Counter Label}
    {output : Nat}
    (hTerm : BigStep machine initial output) :
    ∃ fuel final,
      runFuel machine fuel initial = .halted final ∧ final.output = output := by
  induction hTerm with
  | halt hHalt =>
      exact ⟨0, initial, by simp [runFuel, hHalt], rfl⟩
  | @step configuration next output hStep hRest ih =>
      obtain ⟨fuel, final, hRun, hOutput⟩ := ih
      exact ⟨fuel + 1, final, by
        simp [runFuel, hStep, hRun], hOutput⟩

/-- Any bounded run that returns halted induces a big-step derivation. -/
theorem runFuel_halted_to_BigStep [DecidableEq Counter]
    (machine : CounterMachine Counter Label) :
    ∀ fuel initial final,
      runFuel machine fuel initial = .halted final →
      BigStep machine initial final.output := by
  intro fuel
  induction fuel with
  | zero =>
      intro initial final hRun
      cases hInstruction : machine.instruction initial.label with
      | halt =>
          have hEqual : initial = final := by
            simpa [runFuel, hInstruction] using hRun
          cases hEqual
          exact BigStep.halt hInstruction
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
          have hHalt : machine.instruction initial.label = .halt :=
            (step_eq_none_iff_halt machine initial).mp hStep
          cases hEqual
          exact BigStep.halt hHalt
      | some next =>
          have hRecursive : runFuel machine fuel next = .halted final := by
            simpa [runFuel, hStep] using hRun
          exact BigStep.step hStep (ih next final hRecursive)

/-- Big-step termination is equivalent to a bounded halted execution. -/
theorem BigStep.iff_exists_runFuel [DecidableEq Counter]
    (machine : CounterMachine Counter Label)
    (initial : Configuration Counter Label)
    (output : Nat) :
    BigStep machine initial output ↔
      ∃ fuel final,
        runFuel machine fuel initial = .halted final ∧ final.output = output := by
  constructor
  · exact BigStep.to_runFuel
  · rintro ⟨fuel, final, hRun, hOutput⟩
    have hTerm := runFuel_halted_to_BigStep machine fuel initial final hRun
    simpa [hOutput] using hTerm

/--
Membership in the unbounded Part-valued evaluator is equivalent to the
explicit big-step relation. This connects the structural evaluator with the
machine's existing StateTransition.eval denotation.
-/
theorem runUntilHalt_mem_iff_BigStep [DecidableEq Counter]
    (machine : CounterMachine Counter Label)
    (initial : Configuration Counter Label)
    (output : Nat) :
    output ∈ runUntilHalt machine initial ↔ BigStep machine initial output := by
  rw [runUntilHalt_mem_iff_runFuel_halted]
  exact (BigStep.iff_exists_runFuel machine initial output).symm

/-- Big-step evaluation of a deterministic machine has a unique output. -/
theorem BigStep.deterministic [DecidableEq Counter]
    {machine : CounterMachine Counter Label}
    {initial : Configuration Counter Label}
    {leftOutput rightOutput : Nat}
    (hLeft : BigStep machine initial leftOutput)
    (hRight : BigStep machine initial rightOutput) :
    leftOutput = rightOutput := by
  induction hLeft generalizing rightOutput with
  | halt hHalt =>
      cases hRight with
      | halt =>
          rfl
      | step hStep hRest =>
          have hNone : step machine initial = none :=
            (step_eq_none_iff_halt machine initial).2 hHalt
          rw [hNone] at hStep
          cases hStep
  | @step configuration next leftOutput hStep hRest ih =>
      cases hRight with
      | halt hHalt =>
          have hNone : step machine configuration = none :=
            (step_eq_none_iff_halt machine configuration).2 hHalt
          rw [hNone] at hStep
          cases hStep
      | @step _ rightNext rightOutput hRightStep hRightRest =>
          have hNext : next = rightNext :=
            step_deterministic machine configuration hStep hRightStep
          cases hNext
          exact ih hRightRest

/--
Every finite frontier of a diverging computation is an active configuration,
not a halt state and not a stuck nonterminal state.
-/
theorem Diverges.active_frontier [DecidableEq Counter]
    {machine : CounterMachine Counter Label}
    {initial : Configuration Counter Label}
    (hDiverges : Diverges machine initial) :
    ∀ fuel, ∃ current,
      runFuel machine fuel initial = .fuelExhausted current ∧
      machine.instruction current.label ≠ .halt := by
  intro fuel
  obtain ⟨current, hRun⟩ := hDiverges fuel
  exact ⟨current, hRun,
    runFuel_exhausted_current_is_nonhalt machine fuel initial current hRun⟩

/--
A machine has no finite big-step result exactly when all finite fuel budgets
are exhausted. This is the finite-prefix characterization of operational
divergence for machines whose only terminal instruction is halt.
-/
theorem no_BigStep_iff_Diverges [DecidableEq Counter]
    (machine : CounterMachine Counter Label)
    (initial : Configuration Counter Label) :
    (¬ ∃ output, BigStep machine initial output) ↔
      Diverges machine initial := by
  constructor
  · intro hNoBigStep fuel
    cases hRun : runFuel machine fuel initial with
    | halted final =>
        exact False.elim
          (hNoBigStep ⟨final.output,
            runFuel_halted_to_BigStep machine fuel initial final hRun⟩)
    | fuelExhausted current =>
        exact ⟨current, hRun⟩
  · intro hDiverges hExists
    obtain ⟨output, hTerm⟩ := hExists
    obtain ⟨fuel, final, hRun, hOutput⟩ :=
      BigStep.to_runFuel hTerm
    obtain ⟨current, hExhausted⟩ := hDiverges fuel
    rw [hRun] at hExhausted
    cases hExhausted

/--
The unbounded partial output is empty exactly when the machine diverges.
The theorem states both termination and nontermination directions without
identifying fuel exhaustion with a proof of nontermination by itself.
-/
theorem runUntilHalt_no_output_iff_Diverges [DecidableEq Counter]
    (machine : CounterMachine Counter Label)
    (initial : Configuration Counter Label) :
    (∀ output, output ∉ runUntilHalt machine initial) ↔
      Diverges machine initial := by
  constructor
  · intro hNoOutput
    apply (no_BigStep_iff_Diverges machine initial).mp
    intro hExists
    obtain ⟨output, hTerm⟩ := hExists
    exact hNoOutput output
      ((runUntilHalt_mem_iff_BigStep machine initial output).2 hTerm)
  · intro hDiverges output hMembership
    have hTerm :=
      (runUntilHalt_mem_iff_BigStep machine initial output).1 hMembership
    obtain ⟨fuel, final, hRun, hOutput⟩ :=
      BigStep.to_runFuel hTerm
    obtain ⟨current, hExhausted⟩ := hDiverges fuel
    rw [hRun] at hExhausted
    cases hExhausted


/-- A finite terminating computation whose result is read from a designated counter. -/
inductive RegisterBigStep [DecidableEq Counter]
    (machine : CounterMachine Counter Label)
    (resultCounter : Counter) :
    Configuration Counter Label → Nat → Prop
  | halt {configuration : Configuration Counter Label}
      (hHalt : machine.instruction configuration.label = .halt) :
      RegisterBigStep machine resultCounter configuration
        (configuration.counters resultCounter)
  | step {configuration next : Configuration Counter Label}
      {value : Nat}
      (hStep : step machine configuration = some next)
      (hRest : RegisterBigStep machine resultCounter next value) :
      RegisterBigStep machine resultCounter configuration value

/-- A register-valued big-step result produces a bounded halted execution. -/
theorem RegisterBigStep.to_runFuel [DecidableEq Counter]
    {machine : CounterMachine Counter Label}
    {resultCounter : Counter}
    {initial : Configuration Counter Label}
    {value : Nat}
    (hTerm : RegisterBigStep machine resultCounter initial value) :
    ∃ fuel final,
      runFuel machine fuel initial = .halted final ∧
        final.counters resultCounter = value := by
  induction hTerm with
  | halt hHalt =>
      exact ⟨0, initial, by simp [runFuel, hHalt], rfl⟩
  | @step configuration next value hStep hRest ih =>
      obtain ⟨fuel, final, hRun, hValue⟩ := ih
      exact ⟨fuel + 1, final, by simp [runFuel, hStep, hRun], hValue⟩

/-- Any bounded halted execution yields a register-valued big-step result. -/
theorem runFuel_halted_to_RegisterBigStep [DecidableEq Counter]
    (machine : CounterMachine Counter Label)
    (resultCounter : Counter) :
    ∀ fuel initial final,
      runFuel machine fuel initial = .halted final →
      RegisterBigStep machine resultCounter initial
        (final.counters resultCounter) := by
  intro fuel
  induction fuel with
  | zero =>
      intro initial final hRun
      cases hInstruction : machine.instruction initial.label with
      | halt =>
          have hEqual : initial = final := by
            simpa [runFuel, hInstruction] using hRun
          cases hEqual
          exact RegisterBigStep.halt hInstruction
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
          have hHalt : machine.instruction initial.label = .halt :=
            (step_eq_none_iff_halt machine initial).mp hStep
          cases hEqual
          exact RegisterBigStep.halt hHalt
      | some next =>
          have hRecursive : runFuel machine fuel next = .halted final := by
            simpa [runFuel, hStep] using hRun
          exact RegisterBigStep.step hStep
            (ih next final hRecursive)

/-- Deterministic register-valued big-step computations have unique results. -/
theorem RegisterBigStep.deterministic [DecidableEq Counter]
    {machine : CounterMachine Counter Label}
    {resultCounter : Counter}
    {initial : Configuration Counter Label}
    {leftValue rightValue : Nat}
    (hLeft : RegisterBigStep machine resultCounter initial leftValue)
    (hRight : RegisterBigStep machine resultCounter initial rightValue) :
    leftValue = rightValue := by
  induction hLeft generalizing rightValue with
  | halt hHalt =>
      cases hRight with
      | halt => rfl
      | step hStep hRest =>
          have hNone : step machine initial = none :=
            (step_eq_none_iff_halt machine initial).2 hHalt
          rw [hNone] at hStep
          cases hStep
  | @step configuration next leftValue hStep hRest ih =>
      cases hRight with
      | halt hHalt =>
          have hNone : step machine configuration = none :=
            (step_eq_none_iff_halt machine configuration).2 hHalt
          rw [hNone] at hStep
          cases hStep
      | @step _ rightNext rightValue hRightStep hRightRest =>
          have hNext := step_deterministic machine configuration hStep hRightStep
          cases hNext
          exact ih hRightRest

/-- Read a designated counter from the final configuration of the unbounded evaluator. -/
def runUntilHaltRegister [DecidableEq Counter]
    (machine : CounterMachine Counter Label)
    (initial : Configuration Counter Label)
    (resultCounter : Counter) : Part Nat :=
  (StateTransition.eval (step machine) initial).map
    (fun final => final.counters resultCounter)

/-- A register belongs to the unbounded evaluator iff it has a finite register big-step derivation. -/
theorem runUntilHaltRegister_mem_iff_RegisterBigStep [DecidableEq Counter]
    (machine : CounterMachine Counter Label)
    (initial : Configuration Counter Label)
    (resultCounter : Counter)
    (value : Nat) :
    value ∈ runUntilHaltRegister machine initial resultCounter ↔
      RegisterBigStep machine resultCounter initial value := by
  change value ∈
    (StateTransition.eval (step machine) initial).map
      (fun final => final.counters resultCounter) ↔ _
  constructor
  · intro hMembership
    rcases (Part.mem_map_iff (fun final : Configuration Counter Label =>
      final.counters resultCounter)).1 hMembership with
      ⟨final, hEval, hValue⟩
    obtain ⟨fuel, hRun⟩ := eval_mem_runFuel_halted machine hEval
    have hBig := runFuel_halted_to_RegisterBigStep
      machine resultCounter fuel initial final hRun
    simpa [hValue] using hBig
  · intro hBig
    obtain ⟨fuel, final, hRun, hValue⟩ :=
      RegisterBigStep.to_runFuel hBig
    apply (Part.mem_map_iff
      (fun final : Configuration Counter Label =>
        final.counters resultCounter)).2
    exact ⟨final, runFuel_halted_mem_eval machine fuel initial final hRun,
      hValue⟩


end AINew.Machine.Counter
