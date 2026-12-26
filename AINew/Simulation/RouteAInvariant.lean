import AINew.Simulation.Interface
import AINew.Simulation.RouteA

/-!
# Route-A representation invariant and simulation contracts

This module binds the generic run-level interface to the concrete vanilla
linear-attention construction. The only intentionally external premise in
routeASimulates is the prompt-initialization invariant; the local feed,
decision, stop and output contracts are supplied here.
-/

namespace AINew.Simulation.RouteAInvariant

open AINew.Machine.Counter
open AINew.Machine.Tokens
open AINew.Model.Decoder
open AINew.Model.Transformer
open AINew.Simulation.Interface
open AINew.Simulation.RouteA

universe u

variable {Counter Label : Type u}

variable [Fintype Counter] [Fintype Label]
  [DecidableEq Counter] [DecidableEq Label]

/-- Route-A representation: the vanilla memory stores every counter exactly,
and the residual stream is the canonical encoding of the last discrete token. -/
def Represents
    (machine : CounterMachine Counter Label)
    (inputCounter : Counter)
    (state : (compile machine inputCounter).State)
    (last : MachineToken Counter Label)
    (counters : Counter → Nat)
    (_output : Nat) : Prop :=
  (∀ counter, (state.1 ()).state () counter = (counters counter : ℚ)) ∧
  state.2 = residualVector machine inputCounter last counters

/-- Route A preserves its representation after any legal transition token. -/
theorem feed_spec
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    {state : (compile machine inputCounter).State}
    {last : MachineToken Counter Label} {counters : Counter → Nat} {output : Nat}
    (representation : Represents machine inputCounter state last counters output)
    (token : MachineToken Counter Label)
    (legal : Operation.Legal (token.operation inputCounter) counters) :
    Represents machine inputCounter
      ((compile machine inputCounter).feed state token)
      token
      (Operation.apply (token.operation inputCounter) counters)
      (output + if token.isOutput then 1 else 0) := by
  rcases state with ⟨memory, residual⟩
  rcases representation with ⟨memoryInvariant, residualInvariant⟩
  have fed := compile_feed_represents machine inputCounter memory residual
    counters memoryInvariant token legal
  exact ⟨fed.1, fed.2⟩

/-- Route-A compiled logits have a strict winner equal to the machine's next token. -/
theorem decide_spec
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    {state : (compile machine inputCounter).State}
    {last : MachineToken Counter Label} {counters : Counter → Nat} {output : Nat}
    (representation : Represents machine inputCounter state last counters output)
    {token : MachineToken Counter Label}
    (next : nextToken machine
      { label := last.label machine.start
        counters := counters
        output := output } = some token) :
    StrictWinner ((compile machine inputCounter).logits state) token := by
  have logitsRepresentation :
      (compile machine inputCounter).logits state =
        score machine (last.label machine.start) counters := by
    change matrixVectorProduct (unembedding machine) state.2 =
      score machine (last.label machine.start) counters
    rw [representation.2]
    funext candidate
    exact unembedding_residual_score machine inputCounter last counters candidate
  have nextZeroOutput :
      nextToken machine
        { label := last.label machine.start
          counters := counters
          output := 0 } = some token := by
    simpa [nextToken] using next
  rw [logitsRepresentation]
  exact score_strictWinner machine (last.label machine.start) counters nextZeroOutput

/-- The canonical Route-A stop predicate is exactly the machine's halt instruction. -/
theorem stop_spec
    (machine : CounterMachine Counter Label)
    (token : MachineToken Counter Label) :
    (canonicalDecodingConvention machine).isStop token = true ↔
      machine.instruction (token.label machine.start) = .halt := by
  cases instruction : machine.instruction (token.label machine.start) <;>
    simp [canonicalDecodingConvention, isStopToken, instruction]

/-- The canonical Route-A output predicate counts exactly emit operations. -/
theorem output_spec (machine : CounterMachine Counter Label)
    (token : MachineToken Counter Label) :
    (canonicalDecodingConvention machine).isOutput token = token.isOutput := rfl

/--
Construct the full Route-A simulation contract from a prompt-initialization
proof. The remaining fields are discharged by the one-step memory, residual,
and strict-logit theorems above.
-/
def routeASimulates
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (startInvariant :
      ∀ input,
        SimRel machine (compile machine inputCounter)
          (Represents machine inputCounter)
          (initialConfiguration machine inputCounter input)
          (Decoder.start (compile machine inputCounter)
            (canonicalDecodingConvention machine)
            .bos (List.replicate input .input))) :
    Simulates machine inputCounter
      (compile machine inputCounter)
      (canonicalDecodingConvention machine)
      (Represents machine inputCounter) where
  start_spec := startInvariant
  feed_spec := by
    intro state last counters output token representation legal notBos
    exact feed_spec machine inputCounter representation token legal
  decide_spec := by
    intro state last counters output token representation next
    exact decide_spec machine inputCounter representation next
  stop_spec := stop_spec machine
  output_spec := output_spec machine



/-- Counter store loaded by the unary prompt. -/
def inputCounters (inputCounter : Counter) (input : Nat) : Counter → Nat :=
  fun counter => if counter = inputCounter then input else 0

/-- Last token of BOS followed by a unary prompt. -/
def promptLast (input : Nat) : MachineToken Counter Label :=
  if input = 0 then .bos else .input

/-- Feed a fixed number of unary input tokens to a model state. -/
def feedInputs
    (model : Transformer (MachineToken Counter Label)
      (Coordinate Counter Label) Unit Counter Unit Label) :
    Nat → model.State → model.State
  | 0, state => state
  | count + 1, state =>
      model.feed (feedInputs model count state) .input

/-- Folding a repeated input-token list is the same as feedInputs. -/
theorem feedInputs_eq_foldl_replicate
    (model : Transformer (MachineToken Counter Label)
      (Coordinate Counter Label) Unit Counter Unit Label)
    (count : Nat) (state : model.State) :
    feedInputs model count state =
      (List.replicate count (MachineToken.input : MachineToken Counter Label))
        .foldl model.feed state := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [feedInputs, List.replicate_succ', List.foldl_append, ih]
      rfl

/-- The final prompt token is BOS for empty input and input-token otherwise. -/
theorem promptLast_fold (input : Nat) :
    (List.replicate input (MachineToken.input : MachineToken Counter Label))
      .foldl (fun _ token => token) MachineToken.bos = promptLast input := by
  induction input with
  | zero => rfl
  | succ input ih =>
      rw [List.replicate_succ', List.foldl_append]
      simp [promptLast, ih]

/-- The model state produced by Decoder.start is the BOS feed followed by all unary input feeds. -/
theorem decoderStart_state
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (input : Nat) :
    (Decoder.start (compile machine inputCounter)
      (canonicalDecodingConvention machine)
      .bos (List.replicate input .input)).modelState =
      feedInputs (compile machine inputCounter) input
        ((compile machine inputCounter).feed
          (compile machine inputCounter).initialState .bos) := by
  simp [Decoder.start, feedInputs_eq_foldl_replicate]

/-- The last token retained by Decoder.start agrees with promptLast. -/
theorem decoderStart_last
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (input : Nat) :
    (Decoder.start (compile machine inputCounter)
      (canonicalDecodingConvention machine)
      .bos (List.replicate input .input)).lastToken = promptLast input := by
  simp [Decoder.start, promptLast_fold, promptLast]

/-- Reading BOS establishes the zero-counter Route-A invariant. -/
theorem bos_represents
    (machine : CounterMachine Counter Label) (inputCounter : Counter) :
    Represents machine inputCounter
      ((compile machine inputCounter).feed
        (compile machine inputCounter).initialState .bos)
      .bos (inputCounters inputCounter 0) 0 := by
  have fed := compile_feed_represents machine inputCounter
    (fun _ => emptyMemory (Key := Counter) (Value := Unit))
    (fun _ => 0)
    (fun _ => 0)
    (by intro counter; simp [emptyMemory])
    .bos
    (by trivial)
  simpa [Represents, Transformer.initialState, inputCounters,
    Operation.apply, compile] using fed

/-- Every additional unary input token increments only the designated input counter. -/
theorem feed_input_represents
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    {state : (compile machine inputCounter).State}
    {last : MachineToken Counter Label} {input : Nat}
    (representation : Represents machine inputCounter state last
      (inputCounters inputCounter input) 0) :
    Represents machine inputCounter
      ((compile machine inputCounter).feed state .input)
      .input (inputCounters inputCounter (input + 1)) 0 := by
  rcases state with ⟨memory, residual⟩
  rcases representation with ⟨memoryInvariant, residualInvariant⟩
  have fed := compile_feed_represents machine inputCounter
    memory residual (inputCounters inputCounter input) memoryInvariant
    .input (by trivial)
  have increment :
      Operation.apply (Operation.increment inputCounter)
        (inputCounters inputCounter input) =
        inputCounters inputCounter (input + 1) := by
    funext counter
    by_cases same : counter = inputCounter
    · subst counter
      simp [Operation.apply, inputCounters, Function.update]
    · simp [Operation.apply, inputCounters, Function.update, same]
  rw [increment] at fed
  exact ⟨fed.1, fed.2⟩

/-- BOS followed by n unary input tokens establishes the full Route-A invariant. -/
theorem prompt_represents
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (input : Nat) :
    Represents machine inputCounter
      (feedInputs (compile machine inputCounter) input
        ((compile machine inputCounter).feed
          (compile machine inputCounter).initialState .bos))
      (promptLast input)
      (inputCounters inputCounter input) 0 := by
  induction input with
  | zero =>
      simpa [feedInputs, promptLast, inputCounters] using
        bos_represents machine inputCounter
  | succ input ih =>
      simpa [feedInputs, promptLast] using
        feed_input_represents machine inputCounter ih

/-- Prompt initialization proof for the complete Route-A simulation contract. -/
theorem start_spec
    (machine : CounterMachine Counter Label) (inputCounter : Counter) :
    ∀ input,
      SimRel machine (compile machine inputCounter)
        (Represents machine inputCounter)
        (initialConfiguration machine inputCounter input)
        (Decoder.start (compile machine inputCounter)
          (canonicalDecodingConvention machine)
          .bos (List.replicate input .input)) := by
  intro input
  have stateEquality := decoderStart_state machine inputCounter input
  have lastEquality := decoderStart_last machine inputCounter input
  have promptInvariant := prompt_represents machine inputCounter input
  refine ⟨?_, ?_, rfl⟩
  · rw [lastEquality]
    cases input <;> rfl
  · rw [stateEquality, lastEquality]
    simpa [initialConfiguration, promptLast, inputCounters] using promptInvariant

/-- Fully instantiate the shared run-level interface for Route A. -/
def completeRouteASimulation
    (machine : CounterMachine Counter Label) (inputCounter : Counter) :
    Simulates machine inputCounter
      (compile machine inputCounter)
      (canonicalDecodingConvention machine)
      (Represents machine inputCounter) :=
  routeASimulates machine inputCounter (start_spec machine inputCounter)



/-- Route A computes exactly the same partial output function as its counter machine. -/
theorem run_eq
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (input : Nat) :
    Decoder.run (compile machine inputCounter)
      (canonicalDecodingConvention machine) .bos
      (List.replicate input .input) =
    AINew.Machine.Counter.runInput machine inputCounter input := by
  exact AINew.Simulation.Interface.run_eq
    (completeRouteASimulation machine inputCounter) input

/-- Route A and its counter machine have identical halting domains. -/
theorem run_dom
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (input : Nat) :
    (Decoder.run (compile machine inputCounter)
      (canonicalDecodingConvention machine) .bos
      (List.replicate input .input)).Dom ↔
    (AINew.Machine.Counter.runInput machine inputCounter input).Dom := by
  exact AINew.Simulation.Interface.run_dom
    (completeRouteASimulation machine inputCounter) input

end AINew.Simulation.RouteAInvariant
