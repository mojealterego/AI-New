import AINew.Machine.CounterBigStep

open AINew.Machine.Counter

/-! ## Small terminating and diverging machines -/

def bigStepHaltMachine : CounterMachine Nat Nat where
  start := 0
  instruction := fun _ => .halt

def bigStepInitial : Configuration Nat Nat where
  label := 0
  counters := fun _ => 0
  output := 7

def bigStepEmitMachine : CounterMachine Nat Nat where
  start := 0
  instruction := fun label => if label = 0 then .emit 1 else .halt

def bigStepEmitInitial : Configuration Nat Nat where
  label := 0
  counters := fun _ => 0
  output := 0

def bigStepLoopMachine : CounterMachine Nat Nat where
  start := 0
  instruction := fun _ => .increment 0 0

def bigStepLoopConfiguration (value : Nat) : Configuration Nat Nat where
  label := 0
  counters := fun counter => if counter = 0 then value else 0
  output := 0

/-- The immediate halt case has a one-constructor big-step derivation. -/
example : BigStep bigStepHaltMachine bigStepInitial 7 :=
  BigStep.halt rfl

/-- An emitted output is preserved by big-step semantics. -/
example : BigStep bigStepEmitMachine bigStepEmitInitial 1 := by
  apply BigStep.step (next := {
    label := 1
    counters := fun _ => 0
    output := 1
  })
  · rfl
  · exact BigStep.halt rfl

/-- Big-step termination gives membership in the unbounded partial output. -/
example : 1 ∈ runUntilHalt bigStepEmitMachine bigStepEmitInitial :=
  (runUntilHalt_mem_iff_BigStep
    bigStepEmitMachine bigStepEmitInitial 1).2
    (by
      apply BigStep.step (next := {
        label := 1
        counters := fun _ => 0
        output := 1
      })
      · rfl
      · exact BigStep.halt rfl)

/-- Every value of the immediate-halt machine is uniquely its initial output. -/
example (output : Nat)
    (hTerm : BigStep bigStepHaltMachine bigStepInitial output) :
    output = 7 :=
  BigStep.deterministic hTerm (BigStep.halt rfl)

/-- One increment step advances the loop's counter and remains nonterminal. -/
theorem bigStepLoop_step (value : Nat) :
    step bigStepLoopMachine (bigStepLoopConfiguration value) =
      some (bigStepLoopConfiguration (value + 1)) := by
  simp [step, bigStepLoopMachine, bigStepLoopConfiguration]

/--
For every finite budget, the increment loop is still active and its single
counter has increased by exactly that budget.
-/
theorem bigStepLoop_runFuel (fuel start : Nat) :
    runFuel bigStepLoopMachine fuel (bigStepLoopConfiguration start) =
      .fuelExhausted (bigStepLoopConfiguration (start + fuel)) := by
  induction fuel generalizing start with
  | zero =>
      simp [runFuel, bigStepLoopMachine, bigStepLoopConfiguration]
  | succ fuel ih =>
      rw [runFuel, bigStepLoop_step]
      have hIndex : (start + 1) + fuel = start + (fuel + 1) := by omega
      simpa [hIndex] using ih (start + 1)

/-- The increment loop satisfies the operational divergence predicate. -/
theorem bigStepLoop_diverges :
    Diverges bigStepLoopMachine (bigStepLoopConfiguration 0) := by
  intro fuel
  refine ⟨bigStepLoopConfiguration fuel, ?_⟩
  simpa using bigStepLoop_runFuel fuel 0

/-- No output belongs to the partial evaluator of the increment loop. -/
example :
    ∀ output, output ∉
      runUntilHalt bigStepLoopMachine (bigStepLoopConfiguration 0) :=
  (runUntilHalt_no_output_iff_Diverges
    bigStepLoopMachine (bigStepLoopConfiguration 0)).2
    bigStepLoop_diverges

/-- A diverging machine cannot also have a finite big-step result. -/
example :
    ¬ ∃ output,
      BigStep bigStepLoopMachine (bigStepLoopConfiguration 0) output :=
  (no_BigStep_iff_Diverges
    bigStepLoopMachine (bigStepLoopConfiguration 0)).2
    bigStepLoop_diverges

/-- The two directions of the big-step/bounded-run correspondence are usable. -/
example :
    (∃ fuel final,
      runFuel bigStepEmitMachine fuel bigStepEmitInitial = .halted final ∧
        final.output = 1) ↔
      BigStep bigStepEmitMachine bigStepEmitInitial 1 :=
  (BigStep.iff_exists_runFuel
    bigStepEmitMachine bigStepEmitInitial 1).symm


/-- Every finite frontier of the loop remains at a non-halt instruction. -/
example :
    ∀ fuel, ∃ current,
      runFuel bigStepLoopMachine fuel (bigStepLoopConfiguration 0) =
        .fuelExhausted current ∧
      bigStepLoopMachine.instruction current.label ≠ .halt :=
  Diverges.active_frontier bigStepLoop_diverges

