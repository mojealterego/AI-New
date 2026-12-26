import AINew.Simulation.RouteB
import AINew.Simulation.Interface

/-!
# Route-B recurrent-state invariant and simulation contract

The recurrent state consists of two delta-rule memories:
- the up head stores 1 - 2^(-number of increments);
- the down head stores 1 - 2^(-number of decrements).

The difference of the underlying operation counts is the abstract natural
counter. The residual stream is reconstructed from the last token and the
two current memories; it does not contain a second hidden counter store.
-/

namespace AINew.Simulation.RouteBInvariant

open AINew.Machine.Counter
open AINew.Machine.Tokens
open AINew.Model.Decoder
open AINew.Model.Transformer
open AINew.Simulation.Interface
open AINew.Simulation.RouteB

universe u

variable {Counter Label : Type u}

variable [Fintype Counter] [Fintype Label]
  [DecidableEq Counter] [DecidableEq Label]

/-- Zero natural counter store. -/
def zeroCounters : Counter → Nat := fun _ => 0

/-- Counters loaded by the unary prompt of length n. -/
def inputCounters (inputCounter : Counter) (input : Nat) : Counter → Nat :=
  fun counter => if counter = inputCounter then input else 0

/-- Number of up-head writes represented by the unary input prompt. -/
def inputIncrements (inputCounter : Counter) (input : Nat) : Counter → Nat :=
  fun counter => if counter = inputCounter then input else 0

/-- The prompt contains no decrement writes. -/
def zeroDecrements : Counter → Nat := fun _ => 0

/-- Empty memory for both Boolean-indexed Route-B heads. -/
def emptyMemoryB : LayerMemory Bool Counter Unit :=
  fun _ => emptyMemory

/-- The empty two-head memory represents the all-zero machine store. -/
theorem emptyMemoryInvariantB :
    MemoryInvariantB emptyMemoryB zeroCounters zeroDecrements zeroCounters := by
  refine ⟨?_, ?_, ?_⟩
  · intro counter
    simp [zeroCounters, zeroDecrements]
  · intro counter
    simp [emptyMemoryB, emptyMemory, zeroCounters]
  · intro counter
    simp [emptyMemoryB, emptyMemory, zeroDecrements]

/-- Representation invariant for Route B: exponential up/down memories plus the
residual decoded from those current memories and the latest discrete token. -/
def RepresentsB
    (machine : CounterMachine Counter Label)
    (inputCounter : Counter)
    (state : (compileB machine inputCounter).State)
    (last : MachineToken Counter Label)
    (counters : Counter → Nat)
    (_output : Nat) : Prop :=
  ∃ increments decrements,
    MemoryInvariantB state.1 increments decrements counters ∧
    state.2 = residualFromMemoryB machine inputCounter state.1 last

/-- A legal Route-B token feed updates both memories and reconstructs the residual
from the updated recurrent memory. -/
theorem feedRepresentsB
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    {state : (compileB machine inputCounter).State}
    {last : MachineToken Counter Label}
    {counters : Counter → Nat} {output : Nat}
    (representation : RepresentsB machine inputCounter state last counters output)
    (token : MachineToken Counter Label)
    (legal : Operation.Legal (token.operation inputCounter) counters) :
    RepresentsB machine inputCounter
      ((compileB machine inputCounter).feed state token)
      token
      (Operation.apply (token.operation inputCounter) counters)
      (output + if token.isOutput then 1 else 0) := by
  rcases state with ⟨memory, residual⟩
  rcases representation with ⟨increments, decrements, invariant, residualInvariant⟩
  have invariantNext := updatedMemoryB_preserves machine inputCounter memory
    increments decrements counters invariant token legal
  have feedEquation := compileB_feed_represents machine inputCounter
    memory residual increments decrements counters invariant token legal
  refine ⟨
    fun counter =>
      increments counter + Operation.incCount (token.operation inputCounter) counter,
    fun counter =>
      decrements counter + Operation.decCount (token.operation inputCounter) counter,
    ?_, ?_⟩
  · exact invariantNext
  · rw [feedEquation]

/-- Route-B logits in a represented recurrent state choose the machine's next token. -/
theorem decideSpecB
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    {state : (compileB machine inputCounter).State}
    {last : MachineToken Counter Label}
    {counters : Counter → Nat} {output : Nat}
    (representation : RepresentsB machine inputCounter state last counters output)
    {token : MachineToken Counter Label}
    (next : nextToken machine
      { label := last.label machine.start
        counters := counters
        output := output } = some token) :
    StrictWinner ((compileB machine inputCounter).logits state) token := by
  rcases state with ⟨memory, residual⟩
  rcases representation with ⟨increments, decrements, invariant, residualInvariant⟩
  change StrictWinner
    ((compileB machine inputCounter).logits (memory, residual)) token
  rw [residualInvariant]
  rw [compileB_current_logits machine inputCounter memory
    increments decrements counters invariant last]
  exact scoreB_strictWinner machine (last.label machine.start)
    counters increments decrements invariant (by
      simpa [nextToken] using next)

/-- Canonical Route-B stop predicate is exactly the active machine instruction halt. -/
theorem stopSpecB
    (machine : CounterMachine Counter Label)
    (token : MachineToken Counter Label) :
    (canonicalDecodingConvention machine).isStop token = true ↔
      machine.instruction (token.label machine.start) = .halt := by
  cases instruction : machine.instruction (token.label machine.start) <;>
    simp [canonicalDecodingConvention, isStopToken, instruction]

/-- Canonical Route-B output predicate counts exactly generated emit tokens. -/
theorem outputSpecB
    (machine : CounterMachine Counter Label)
    (token : MachineToken Counter Label) :
    (canonicalDecodingConvention machine).isOutput token = token.isOutput := rfl

/-- Invariant for the first prompt token BOS: both memories are still empty. -/
theorem bosRepresentsB
    (machine : CounterMachine Counter Label) (inputCounter : Counter) :
    RepresentsB machine inputCounter
      ((compileB machine inputCounter).feed
        (compileB machine inputCounter).initialState .bos)
      .bos zeroCounters 0 := by
  have feedEquation := compileB_feed_represents machine inputCounter
    emptyMemoryB (fun _ => 0)
    zeroCounters zeroDecrements zeroCounters
    emptyMemoryInvariantB .bos trivial
  have nextInvariant :=
    updatedMemoryB_preserves machine inputCounter emptyMemoryB
      zeroCounters zeroDecrements zeroCounters emptyMemoryInvariantB
      .bos trivial
  refine ⟨zeroCounters, zeroDecrements, ?_, ?_⟩
  · simpa [emptyMemoryB, updatedMemoryB, Operation.incCount,
      Operation.decCount, Operation.apply, zeroCounters, zeroDecrements] using
      nextInvariant
  · exact feedEquation.2

/-- Feeding one unary input token increments only the designated input counter
and preserves the Route-B memory representation. -/
theorem feedInputRepresentsB
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    {state : (compileB machine inputCounter).State}
    {last : MachineToken Counter Label}
    (input : Nat)
    (representation : RepresentsB machine inputCounter state last
      (inputCounters inputCounter input) 0) :
    RepresentsB machine inputCounter
      ((compileB machine inputCounter).feed state .input)
      .input
      (inputCounters inputCounter (input + 1))
      0 := by
  have legal : Operation.Legal (Operation.increment inputCounter)
      (inputCounters inputCounter input) := trivial
  have fed := feedRepresentsB machine inputCounter
    (output := 0) representation .input legal
  rcases fed with ⟨increments, decrements, invariant, residual⟩
  refine ⟨increments, decrements, ?_, residual⟩
  have countersEq :
      Operation.apply (Operation.increment inputCounter)
        (inputCounters inputCounter input) =
        inputCounters inputCounter (input + 1) := by
    funext counter
    by_cases same : counter = inputCounter
    · subst counter
      simp [Operation.apply, inputCounters, Function.update]
    · have different : inputCounter ≠ counter := Ne.symm same
      simp [Operation.apply, inputCounters, Function.update, same, different]
  rw [countersEq] at invariant
  exact invariant

/-- Feed n unary input tokens after the BOS token. -/
def feedInputsB
    (model : Transformer (MachineToken Counter Label)
      (DimB Counter Label) Bool Counter Unit (Label ⊕ Label)) :
    Nat → model.State → model.State
  | 0, state => state
  | count + 1, state => model.feed (feedInputsB model count state) .input

/-- Final prompt token: BOS for zero input, otherwise the final unary input token. -/
def promptLastB (input : Nat) : MachineToken Counter Label :=
  if input = 0 then .bos else .input

/-- Folding n copies of the input token is the recursive feedInputsB function. -/
theorem feedInputsB_eq_foldl
    (model : Transformer (MachineToken Counter Label)
      (DimB Counter Label) Bool Counter Unit (Label ⊕ Label))
    (count : Nat) (state : model.State) :
    feedInputsB model count state =
      (List.replicate count (MachineToken.input : MachineToken Counter Label))
        .foldl model.feed state := by
  induction count with
  | zero => rfl
  | succ count ih =>
      rw [feedInputsB, List.replicate_succ', List.foldl_append, ih]
      rfl

/-- Decoder.start stores the same recurrent model state as BOS followed by n input feeds. -/
theorem decoderStartStateB
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (input : Nat) :
    (Decoder.start (compileB machine inputCounter)
      (canonicalDecodingConvention machine) .bos (List.replicate input .input)).modelState =
      feedInputsB (compileB machine inputCounter) input
        ((compileB machine inputCounter).feed
          (compileB machine inputCounter).initialState .bos) := by
  simp [Decoder.start, feedInputsB_eq_foldl]

/-- The last token of a unary input list is BOS for length zero and input otherwise. -/
theorem promptLastFoldB (input : Nat) :
    (List.replicate input (MachineToken.input : MachineToken Counter Label))
      .foldl (fun _ token => token) MachineToken.bos = promptLastB input := by
  induction input with
  | zero => rfl
  | succ input ih =>
      rw [List.replicate_succ', List.foldl_append]
      simp [promptLastB, ih]

/-- Decoder.start retains BOS for the empty prompt and input for a nonempty unary prompt. -/
theorem decoderStartLastB
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (input : Nat) :
    (Decoder.start (compileB machine inputCounter)
      (canonicalDecodingConvention machine) .bos (List.replicate input .input)).lastToken =
      promptLastB input := by
  simp [Decoder.start, promptLastFoldB]

/-- BOS followed by n unary input tokens establishes the full Route-B invariant. -/
theorem promptRepresentsB
    (machine : CounterMachine Counter Label) (inputCounter : Counter) :
    ∀ input,
      RepresentsB machine inputCounter
        (feedInputsB (compileB machine inputCounter) input
          ((compileB machine inputCounter).feed
            (compileB machine inputCounter).initialState .bos))
        (promptLastB input)
        (inputCounters inputCounter input)
        0 := by
  intro input
  induction input with
  | zero =>
      simpa [feedInputsB, promptLastB, inputCounters] using
        bosRepresentsB machine inputCounter
  | succ input ih =>
      simpa [feedInputsB, promptLastB, inputCounters] using
        feedInputRepresentsB machine inputCounter input ih

/-- Prompt initialization proof for the complete Route-B simulation contract. -/
theorem startSpecB
    (machine : CounterMachine Counter Label) (inputCounter : Counter) :
    ∀ input,
      SimRel machine (compileB machine inputCounter)
        (RepresentsB machine inputCounter)
        (initialConfiguration machine inputCounter input)
        (Decoder.start (compileB machine inputCounter)
          (canonicalDecodingConvention machine)
          .bos (List.replicate input .input)) := by
  intro input
  have stateEquality := decoderStartStateB machine inputCounter input
  have lastEquality := decoderStartLastB machine inputCounter input
  have promptInvariant := promptRepresentsB machine inputCounter input
  refine ⟨?_, ?_, rfl⟩
  · rw [lastEquality]
    cases input <;> rfl
  · rw [stateEquality, lastEquality]
    simpa [initialConfiguration, promptLastB, inputCounters] using promptInvariant

/-- Fully instantiate the route-independent simulation contract for Route B. -/
def completeRouteBSimulation
    (machine : CounterMachine Counter Label) (inputCounter : Counter) :
    Simulates machine inputCounter
      (compileB machine inputCounter)
      (canonicalDecodingConvention machine)
      (RepresentsB machine inputCounter) where
  start_spec := startSpecB machine inputCounter
  feed_spec := by
    intro state last counters output token representation legal notBos
    exact feedRepresentsB machine inputCounter representation token legal
  decide_spec := by
    intro state last counters output token representation next
    exact decideSpecB machine inputCounter representation next
  stop_spec := stopSpecB machine
  output_spec := outputSpecB machine

/-- Route B computes exactly the same partial output function as its counter machine. -/
theorem runEqB
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (input : Nat) :
    Decoder.run (compileB machine inputCounter)
      (canonicalDecodingConvention machine) .bos
      (List.replicate input .input) =
    AINew.Machine.Counter.runInput machine inputCounter input := by
  exact AINew.Simulation.Interface.run_eq
    (completeRouteBSimulation machine inputCounter) input

/-- Route B and its counter machine have identical halting domains. -/
theorem runDomB
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (input : Nat) :
    (Decoder.run (compileB machine inputCounter)
      (canonicalDecodingConvention machine) .bos
      (List.replicate input .input)).Dom ↔
    (AINew.Machine.Counter.runInput machine inputCounter input).Dom := by
  exact AINew.Simulation.Interface.run_dom
    (completeRouteBSimulation machine inputCounter) input

end AINew.Simulation.RouteBInvariant
