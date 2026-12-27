import AINew.Machine.CounterBigStep
import AINew.Machine.CounterComposition
import AINew.Machine.CounterCompositionLoop
import AINew.Machine.StructuredProgram

/-!
# Structural-program compiler: primitive lowering and composition layout

This checkpoint lowers Zero and Successor to deterministic counter machines.
The compiler package records the input and result registers explicitly.
Composition uses the existing disjoint-register linker: the inner result
register is connected to the outer input register.

Pairing, projections, primitive recursion and mu-search are deliberately
reported as unsupported by this first lowering pass. Their compilation needs
verified register-copy, arithmetic and loop macros.
-/

namespace AINew.Machine.StructuredProgram.CounterCompiler

open AINew.Machine.Counter
open AINew.Machine.CounterComposition
open AINew.Machine.CounterCompositionLoop
open AINew.Machine.StructuredProgram

/-- An existentially typed counter-machine package with an explicit ABI. -/
structure CompiledProgram where
  Counter : Type
  Label : Type
  counterDecidableEq : DecidableEq Counter
  machine : CounterMachine Counter Label
  inputCounter : Counter
  resultCounter : Counter

/-- Read the designated result register after the unbounded machine execution. -/
def denoteCompiled (compiled : CompiledProgram) (input : Nat) : Part Nat := by
  letI : DecidableEq compiled.Counter := compiled.counterDecidableEq
  exact runUntilHaltRegister compiled.machine
    (initialConfiguration compiled.machine compiled.inputCounter input)
    compiled.resultCounter

/-- Add a constant to the observable output without changing the machine's control or registers. -/
def shiftOutput {Counter Label : Type}
    (configuration : Configuration Counter Label) (offset : Nat) :
    Configuration Counter Label :=
  { configuration with output := configuration.output + offset }

/-- Single-step execution commutes with adding a fixed output offset. -/
theorem step_shiftOutput
    {Counter Label : Type} [DecidableEq Counter]
    (machine : CounterMachine Counter Label)
    (configuration : Configuration Counter Label)
    (offset : Nat) :
    step machine (shiftOutput configuration offset) =
      Option.map (fun next => shiftOutput next offset)
        (step machine configuration) := by
  cases hInstruction : machine.instruction configuration.label with
  | increment counter next =>
      simp [step, shiftOutput, hInstruction]
  | zeroOrDecrement counter zeroBranch positiveBranch =>
      by_cases hZero : configuration.counters counter = 0 <;>
        simp [step, shiftOutput, hInstruction, hZero]
  | emit next =>
      have hOutput :
          configuration.output + offset + 1 =
            configuration.output + 1 + offset := by
        omega
      simp [step, shiftOutput, hInstruction, hOutput]
  | halt =>
      simp [step, shiftOutput, hInstruction]

/-- Register-valued termination is invariant under a constant output offset. -/
theorem RegisterBigStep.output_shift
    {Counter Label : Type} [DecidableEq Counter]
    {machine : CounterMachine Counter Label}
    {resultCounter : Counter}
    {initial : Configuration Counter Label}
    {value offset : Nat}
    (hTerm : RegisterBigStep machine resultCounter initial value) :
    RegisterBigStep machine resultCounter
      (shiftOutput initial offset) value := by
  induction hTerm with
  | halt hHalt =>
      exact RegisterBigStep.halt hHalt
  | @step configuration next value hStep hRest ih =>
      apply RegisterBigStep.step
      · have hShift :
            step machine (shiftOutput configuration offset) =
              some (shiftOutput next offset) := by
          rw [step_shiftOutput, hStep]
          rfl
        exact hShift
      · exact ih

/-- Turn a register-valued big-step derivation into an exact finite transition trace. -/
theorem RegisterBigStep.to_steps
    {Counter Label : Type} [DecidableEq Counter]
    {machine : CounterMachine Counter Label}
    {resultCounter : Counter}
    {initial : Configuration Counter Label}
    {value : Nat}
    (hTerm : RegisterBigStep machine resultCounter initial value) :
    ∃ fuel final,
      Steps machine fuel initial final ∧
      final.counters resultCounter = value ∧
      machine.instruction final.label = .halt := by
  induction hTerm with
  | halt hHalt =>
      exact ⟨0, initial, Steps.refl _, rfl, hHalt⟩
  | @step configuration next value hStep hRest ih =>
      obtain ⟨fuel, final, hSteps, hValue, hHalt⟩ := ih
      exact ⟨fuel + 1, final, Steps.tail hStep hSteps, hValue, hHalt⟩

/-- The Zero primitive returns zero and leaves the input register untouched. -/
def zeroMachine : CounterMachine (Fin 2) (Fin 1) where
  start := 0
  instruction := fun _ => .halt

def zeroCompiled : CompiledProgram where
  Counter := Fin 2
  Label := Fin 1
  counterDecidableEq := inferInstance
  machine := zeroMachine
  inputCounter := 0
  resultCounter := 1

/--
The Successor primitive consumes the input register, increments the result
register once per consumed input unit, then adds one on the zero branch.
Counter 0 is input; counter 1 is result.
-/
def successorMachine : CounterMachine (Fin 2) (Fin 4) where
  start := 0
  instruction := fun label =>
    if label = 0 then .zeroOrDecrement 0 2 1
    else if label = 1 then .increment 1 0
    else if label = 2 then .increment 1 3
    else .halt

def successorCompiled : CompiledProgram where
  Counter := Fin 2
  Label := Fin 4
  counterDecidableEq := inferInstance
  machine := successorMachine
  inputCounter := 0
  resultCounter := 1

/-- Canonical intermediate configuration for the Successor lowering proof. -/
def successorState (label : Fin 4) (input result : Nat) :
    Configuration (Fin 2) (Fin 4) where
  label := label
  counters := fun counter => if counter = 0 then input else result
  output := 0

/-- Positive input: decrement it and enter the result-increment instruction. -/
theorem successor_positive_step (input accumulator : Nat) :
    step successorMachine (successorState 0 (input + 1) accumulator) =
      some (successorState 1 input accumulator) := by
  simp [step, successorMachine, successorState]

/-- The loop body increments the result register and returns to the test. -/
theorem successor_accumulate_step (input accumulator : Nat) :
    step successorMachine (successorState 1 input accumulator) =
      some (successorState 0 input (accumulator + 1)) := by
  simp [step, successorMachine, successorState]

/-- Zero input exits the loop without changing either register. -/
theorem successor_zero_step (accumulator : Nat) :
    step successorMachine (successorState 0 0 accumulator) =
      some (successorState 2 0 accumulator) := by
  simp [step, successorMachine, successorState]

/-- The zero branch performs the final increment and reaches halt. -/
theorem successor_finish_step (accumulator : Nat) :
    step successorMachine (successorState 2 0 accumulator) =
      some (successorState 3 0 (accumulator + 1)) := by
  simp [step, successorMachine, successorState]

/-- The Successor machine computes input plus one in its designated result register. -/
theorem successor_register_bigStep_aux (input accumulator : Nat) :
    RegisterBigStep successorMachine 1
      (successorState 0 input accumulator)
      (accumulator + input + 1) := by
  induction input generalizing accumulator with
  | zero =>
      apply RegisterBigStep.step (next := successorState 2 0 accumulator)
      · exact successor_zero_step accumulator
      · apply RegisterBigStep.step
          (next := successorState 3 0 (accumulator + 1))
        · exact successor_finish_step accumulator
        · exact RegisterBigStep.halt rfl
  | succ input ih =>
      apply RegisterBigStep.step
        (next := successorState 1 input accumulator)
      · exact successor_positive_step input accumulator
      · apply RegisterBigStep.step
          (next := successorState 0 input (accumulator + 1))
        · exact successor_accumulate_step input accumulator
        · have hRecursive := ih (accumulator + 1)
          have hValue :
              (accumulator + 1) + input + 1 =
                accumulator + (input + 1) + 1 := by
            omega
          simpa [hValue] using hRecursive

/-- Zero's compiled Part-valued result contains zero as a defined result for every input. -/
theorem zeroCompiled_correct (input : Nat) :
    0 ∈ denoteCompiled zeroCompiled input := by
  change 0 ∈ runUntilHaltRegister zeroMachine
    (initialConfiguration zeroMachine 0 input) 1
  apply (runUntilHaltRegister_mem_iff_RegisterBigStep
    zeroMachine (initialConfiguration zeroMachine 0 input) 1 0).2
  exact RegisterBigStep.halt rfl

/-- Successor's compiled Part-valued result contains input plus one. -/
theorem successorCompiled_correct (input : Nat) :
    input + 1 ∈ denoteCompiled successorCompiled input := by
  change input + 1 ∈ runUntilHaltRegister successorMachine
    (initialConfiguration successorMachine 0 input) 1
  apply (runUntilHaltRegister_mem_iff_RegisterBigStep
    successorMachine (initialConfiguration successorMachine 0 input)
    1 (input + 1)).2
  have hInitial :
      initialConfiguration successorMachine 0 input =
        successorState 0 input 0 := rfl
  rw [hInitial]
  simpa using successor_register_bigStep_aux input 0

/-- Compose two compiled packages by linking the inner result to the outer input. -/
def composeCompiled (outer inner : CompiledProgram) : CompiledProgram := by
  letI : DecidableEq inner.Counter := inner.counterDecidableEq
  letI : DecidableEq outer.Counter := outer.counterDecidableEq
  let linkedMachine :=
    composeMachine inner.machine outer.machine
      inner.resultCounter outer.inputCounter
  exact {
    Counter := Sum inner.Counter outer.Counter
    Label := CompositionLabel inner.Label outer.Label
    counterDecidableEq := inferInstance
    machine := linkedMachine
    inputCounter := Sum.inl inner.inputCounter
    resultCounter := Sum.inr outer.resultCounter
  }

/--
If the inner and outer packages each terminate with a designated register
value, their linked machine terminates with the outer result. The inner value
is transferred into the outer input register; the shared output history is
preserved by shifting the outer trace by the inner final output.
-/
theorem composeCompiled_registerBigStep
    (outer inner : CompiledProgram)
    (input intermediate output : Nat)
    (hInner :
      RegisterBigStep inner.machine inner.resultCounter
        (initialConfiguration inner.machine inner.inputCounter input)
        intermediate)
    (hOuter :
      RegisterBigStep outer.machine outer.resultCounter
        (initialConfiguration outer.machine outer.inputCounter intermediate)
        output) :
    RegisterBigStep
      (composeMachine inner.machine outer.machine
        inner.resultCounter outer.inputCounter)
      (.inr outer.resultCounter)
      (initialCompositionConfiguration inner.machine outer.machine
        inner.inputCounter input)
      output := by
  letI : DecidableEq inner.Counter := inner.counterDecidableEq
  letI : DecidableEq outer.Counter := outer.counterDecidableEq
  obtain ⟨firstFuel, firstFinal, hFirstSteps, hFirstResult, hFirstHalt⟩ :=
    RegisterBigStep.to_steps hInner
  let secondBase :=
    initialConfiguration outer.machine outer.inputCounter intermediate
  let secondInitial := shiftOutput secondBase firstFinal.output
  have hOuterShift :
      RegisterBigStep outer.machine outer.resultCounter secondInitial output := by
    simpa [secondInitial] using
      RegisterBigStep.output_shift hOuter firstFinal.output
  obtain ⟨secondFuel, secondFinal, hSecondSteps, hSecondResult, hSecondHalt⟩ :=
    RegisterBigStep.to_steps hOuterShift
  let secondInitialCounters : outer.Counter → Nat := fun _ => 0
  let stores : TransferStores inner.Counter outer.Counter :=
    { first := firstFinal.counters
      second := secondInitialCounters }
  have hTransferredSecond :
      (transferStores inner.resultCounter outer.inputCounter
        intermediate stores).second = secondBase.counters := by
    funext counter
    by_cases hCounter : counter = outer.inputCounter
    · subst counter
      have hAdd := transferStores_second_add
        inner.resultCounter outer.inputCounter intermediate stores
      simpa [stores, secondInitialCounters] using hAdd
    · have hOther := transferStores_second_other
        inner.resultCounter outer.inputCounter intermediate stores counter hCounter
      simpa [stores, secondInitialCounters, secondBase,
        initialConfiguration, hCounter] using hOther
  have hSecondStart : secondInitial.label = outer.machine.start := by
    simp [secondInitial, secondBase, initialConfiguration, shiftOutput]
  have hSecondCounters :
      secondInitial.counters =
        (transferStores inner.resultCounter outer.inputCounter
          intermediate stores).second := by
    simpa [secondInitial, shiftOutput] using hTransferredSecond.symm
  have hSecondOutput : secondInitial.output = firstFinal.output := by
    simp [secondInitial, secondBase, shiftOutput, initialConfiguration]
  have hLinkedSteps :
      Steps (composeMachine inner.machine outer.machine
          inner.resultCounter outer.inputCounter)
        (firstFuel + ((2 * intermediate + 1) + secondFuel))
        (initialCompositionConfiguration inner.machine outer.machine
          inner.inputCounter input)
        (embedSecondConfiguration
          (transferStores inner.resultCounter outer.inputCounter
            intermediate stores).first
          secondFinal) := by
    simpa [initialCompositionConfiguration, initialConfiguration,
      embedFirstConfiguration, linkedConfiguration, secondInitialCounters,
      stores] using
      (compose_steps_of_sequential_steps
        inner.machine outer.machine inner.resultCounter outer.inputCounter
        intermediate firstFuel secondFuel
        (initialConfiguration inner.machine inner.inputCounter input)
        firstFinal hFirstSteps hFirstHalt hFirstResult
        secondInitialCounters secondInitial secondFinal
        hSecondStart hSecondCounters hSecondOutput hSecondSteps)
  let linkedMachine :=
    composeMachine inner.machine outer.machine
      inner.resultCounter outer.inputCounter
  let linkedFinal :=
    embedSecondConfiguration
      (transferStores inner.resultCounter outer.inputCounter
        intermediate stores).first
      secondFinal
  have hFuel :
      runFuel linkedMachine
        (firstFuel + ((2 * intermediate + 1) + secondFuel))
        (initialCompositionConfiguration inner.machine outer.machine
          inner.inputCounter input) =
      runFuel linkedMachine 0 linkedFinal :=
    runFuel_of_steps linkedMachine
      (firstFuel + ((2 * intermediate + 1) + secondFuel))
      (initialCompositionConfiguration inner.machine outer.machine
        inner.inputCounter input)
      linkedFinal hLinkedSteps
  have hZero :
      runFuel linkedMachine 0 linkedFinal = .halted linkedFinal := by
    simp [runFuel, linkedMachine, linkedFinal, composeMachine,
      embedSecondConfiguration, linkedConfiguration, hSecondHalt]
  have hRun :=
    hFuel.trans hZero
  have hRegister := runFuel_halted_to_RegisterBigStep
    linkedMachine (.inr outer.resultCounter)
    (firstFuel + ((2 * intermediate + 1) + secondFuel))
    (initialCompositionConfiguration inner.machine outer.machine
      inner.inputCounter input)
    linkedFinal hRun
  simpa [linkedFinal, embedSecondConfiguration,
    linkedConfiguration] using hRegister

/-- A defined inner result followed by a defined outer result remains defined after linking. -/
theorem composeCompiled_preserves_values
    (outer inner : CompiledProgram)
    (input intermediate output : Nat)
    (hInner : intermediate ∈ denoteCompiled inner input)
    (hOuter : output ∈ denoteCompiled outer intermediate) :
    output ∈ denoteCompiled (composeCompiled outer inner) input := by
  letI : DecidableEq inner.Counter := inner.counterDecidableEq
  letI : DecidableEq outer.Counter := outer.counterDecidableEq
  have hInnerBig :
      RegisterBigStep inner.machine inner.resultCounter
        (initialConfiguration inner.machine inner.inputCounter input)
        intermediate := by
    exact (runUntilHaltRegister_mem_iff_RegisterBigStep
      inner.machine
      (initialConfiguration inner.machine inner.inputCounter input)
      inner.resultCounter intermediate).1 hInner
  have hOuterBig :
      RegisterBigStep outer.machine outer.resultCounter
        (initialConfiguration outer.machine outer.inputCounter intermediate)
        output := by
    exact (runUntilHaltRegister_mem_iff_RegisterBigStep
      outer.machine
      (initialConfiguration outer.machine outer.inputCounter intermediate)
      outer.resultCounter output).1 hOuter
  change output ∈ runUntilHaltRegister
    (composeMachine inner.machine outer.machine
      inner.resultCounter outer.inputCounter)
    (initialConfiguration
      (composeMachine inner.machine outer.machine
        inner.resultCounter outer.inputCounter)
      (.inl inner.inputCounter) input)
    (.inr outer.resultCounter)
  apply (runUntilHaltRegister_mem_iff_RegisterBigStep
    (composeMachine inner.machine outer.machine
      inner.resultCounter outer.inputCounter)
    (initialConfiguration
      (composeMachine inner.machine outer.machine
        inner.resultCounter outer.inputCounter)
      (.inl inner.inputCounter) input)
    (.inr outer.resultCounter) output).2
  have hInitial :
      initialConfiguration
        (composeMachine inner.machine outer.machine
          inner.resultCounter outer.inputCounter)
        (.inl inner.inputCounter) input =
      initialCompositionConfiguration inner.machine outer.machine
        inner.inputCounter input := by
    apply Configuration.ext
    · rfl
    · funext counter
      cases counter with
      | inl counter =>
          simp [initialCompositionConfiguration, initialConfiguration,
            composeMachine, linkedConfiguration]
      | inr counter =>
          simp [initialCompositionConfiguration, initialConfiguration,
            composeMachine, linkedConfiguration]
    · rfl
  rw [hInitial]
  exact composeCompiled_registerBigStep
    outer inner input intermediate output hInnerBig hOuterBig

/--
First executable compiler pass. It supports Zero, Successor and recursively
nested Composition. All other AST constructors return none rather than a
placeholder machine.
-/
def compileSupported : Program → Option CompiledProgram
  | .zero => some zeroCompiled
  | .successor => some successorCompiled
  | .compose outer inner =>
      match compileSupported inner, compileSupported outer with
      | some innerMachine, some outerMachine =>
          some (composeCompiled outerMachine innerMachine)
      | _, _ => none
  | .leftProjection => none
  | .rightProjection => none
  | .pair _ _ => none
  | .primitiveRecursion _ _ => none
  | .mu _ => none

@[simp] theorem compileSupported_zero :
    compileSupported Program.zero = some zeroCompiled := rfl

@[simp] theorem compileSupported_successor :
    compileSupported Program.successor = some successorCompiled := rfl

@[simp] theorem compileSupported_compose (outer inner : Program) :
    compileSupported (Program.compose outer inner) =
      (match compileSupported inner, compileSupported outer with
       | some innerMachine, some outerMachine =>
           some (composeCompiled outerMachine innerMachine)
       | _, _ => none) := rfl



/--
Forward semantic preservation for every AST node accepted by
compileSupported. A defined source result remains a defined value in the
compiled register semantics. The converse is a separate completeness
obligation and is not claimed by this theorem.
-/
theorem compileSupported_preserves_defined_results :
    ∀ program compiled,
      compileSupported program = some compiled →
      ∀ input output,
        output ∈ denote program input →
        output ∈ denoteCompiled compiled input := by
  intro program
  induction program with
  | zero =>
      intro compiled hCompile input output hOutput
      have hCompiled :
          zeroCompiled = compiled :=
        Option.some.inj (by simpa [compileSupported] using hCompile)
      cases hCompiled
      have hValue : output = 0 := by
        simpa [denote] using hOutput
      subst output
      exact zeroCompiled_correct input
  | successor =>
      intro compiled hCompile input output hOutput
      have hCompiled :
          successorCompiled = compiled :=
        Option.some.inj (by simpa [compileSupported] using hCompile)
      cases hCompiled
      have hValue : output = input + 1 := by
        simpa [denote] using hOutput
      subst output
      exact successorCompiled_correct input
  | leftProjection =>
      intro compiled hCompile
      simp [compileSupported] at hCompile
  | rightProjection =>
      intro compiled hCompile
      simp [compileSupported] at hCompile
  | pair left right ihLeft ihRight =>
      intro compiled hCompile
      simp [compileSupported] at hCompile
  | compose outer inner ihOuter ihInner =>
      intro compiled hCompile input output hOutput
      cases hInner : compileSupported inner with
      | none =>
          simp [compileSupported, hInner] at hCompile
      | some innerCompiled =>
          cases hOuter : compileSupported outer with
          | none =>
              simp [compileSupported, hInner, hOuter] at hCompile
          | some outerCompiled =>
              have hCompiled :
                  composeCompiled outerCompiled innerCompiled = compiled :=
                Option.some.inj (by
                  simpa [compileSupported, hInner, hOuter] using hCompile)
              cases hCompiled
              change output ∈ (denote inner input >>= denote outer) at hOutput
              rcases Part.mem_bind_iff.mp hOutput with
                ⟨intermediate, hInnerValue, hOuterValue⟩
              have hInnerCompiled :=
                ihInner innerCompiled hInner input intermediate hInnerValue
              have hOuterCompiled :=
                ihOuter outerCompiled hOuter intermediate output hOuterValue
              exact composeCompiled_preserves_values
                outerCompiled innerCompiled input intermediate output
                hInnerCompiled hOuterCompiled
  | primitiveRecursion base step ihBase ihStep =>
      intro compiled hCompile
      simp [compileSupported] at hCompile
  | mu predicate ihPredicate =>
      intro compiled hCompile
      simp [compileSupported] at hCompile



/--
Every AST program accepted by the first compiler pass is total. The accepted
constructors are Zero, Successor and Composition of already accepted
programs; totality of composition follows from Part's bind membership rule.
-/
theorem compileSupported_total :
    ∀ program compiled,
      compileSupported program = some compiled →
      ∀ input, ∃ output, output ∈ denote program input := by
  intro program
  induction program with
  | zero =>
      intro compiled hCompile input
      exact ⟨0, by simp [denote]⟩
  | successor =>
      intro compiled hCompile input
      exact ⟨input + 1, by simp [denote]⟩
  | leftProjection =>
      intro compiled hCompile
      simp [compileSupported] at hCompile
  | rightProjection =>
      intro compiled hCompile
      simp [compileSupported] at hCompile
  | pair left right ihLeft ihRight =>
      intro compiled hCompile
      simp [compileSupported] at hCompile
  | compose outer inner ihOuter ihInner =>
      intro compiled hCompile input
      cases hInner : compileSupported inner with
      | none =>
          simp [compileSupported, hInner] at hCompile
      | some innerCompiled =>
          cases hOuter : compileSupported outer with
          | none =>
              simp [compileSupported, hInner, hOuter] at hCompile
          | some outerCompiled =>
              obtain ⟨intermediate, hInnerValue⟩ :=
                ihInner innerCompiled hInner input
              obtain ⟨output, hOuterValue⟩ :=
                ihOuter outerCompiled hOuter intermediate
              exact ⟨output,
                Part.mem_bind_iff.mpr
                  ⟨intermediate, hInnerValue, hOuterValue⟩⟩
  | primitiveRecursion base step ihBase ihStep =>
      intro compiled hCompile
      simp [compileSupported] at hCompile
  | mu predicate ihPredicate =>
      intro compiled hCompile
      simp [compileSupported] at hCompile

/--
Reverse semantic preservation for the accepted AST subset. Since every
accepted source program is total, its source result and compiled result are
both members of the same deterministic Part value; Part subsingletonness
forces the two values to be equal.
-/
theorem compileSupported_reflects_defined_results :
    ∀ program compiled,
      compileSupported program = some compiled →
      ∀ input output,
        output ∈ denoteCompiled compiled input →
        output ∈ denote program input := by
  intro program compiled hCompile input output hCompiled
  obtain ⟨sourceValue, hSource⟩ :=
    compileSupported_total program compiled hCompile input
  have hForward :=
    compileSupported_preserves_defined_results
      program compiled hCompile input sourceValue hSource
  have hEqual : output = sourceValue :=
    Part.mem_unique hCompiled hForward
  simpa [hEqual] using hSource

/-- Exact Part-valued semantic equivalence for every AST program accepted by compileSupported. -/
theorem compileSupported_correct_iff
    (program : Program)
    (compiled : CompiledProgram)
    (hCompile : compileSupported program = some compiled)
    (input output : Nat) :
    output ∈ denote program input ↔
      output ∈ denoteCompiled compiled input := by
  constructor
  · exact compileSupported_preserves_defined_results
      program compiled hCompile input output
  · exact compileSupported_reflects_defined_results
      program compiled hCompile input output

end AINew.Machine.StructuredProgram.CounterCompiler
