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

end AINew.Simulation.RouteAInvariant
