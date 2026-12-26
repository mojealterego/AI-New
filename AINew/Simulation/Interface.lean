import Mathlib.Computability.StateTransition
import Mathlib.Data.Part
import AINew.Model.Decoder
import AINew.Machine.Tokens

/-!
# Shared counter-machine simulation interface

A route proves that a transformer implements a counter machine by providing:
- an invariant relating its recurrent state to the machine counters;
- a feed theorem showing that a legal transition token updates the invariant;
- a decision theorem showing that the machine's next token is a strict logit winner;
- exact stop-token and output-token contracts.

The shared theorem then lifts this one-token correspondence to unbounded
partial-function semantics using Mathlib's StateTransition.eval.
-/

namespace AINew.Simulation.Interface

open AINew.Machine.Counter
open AINew.Machine.Tokens
open AINew.Model.Decoder
open AINew.Model.Transformer

universe u

variable {Counter Label D H K V Hidden : Type u}

variable [Fintype Counter] [Fintype Label]
  [DecidableEq Counter] [DecidableEq Label]
  [Fintype D] [Fintype H] [Fintype K] [DecidableEq K]
  [Fintype V] [Fintype Hidden]

/-- Relation between an abstract machine configuration and a decoder state. -/
def SimRel
    (machine : CounterMachine Counter Label)
    (model : Transformer (MachineToken Counter Label) D H K V Hidden)
    (represents : model.State → MachineToken Counter Label → Counter → Nat → Prop)
    (configuration : Configuration Counter Label)
    (state : DecodeState (MachineToken Counter Label) model.State) : Prop :=
  state.lastToken.label machine.start = configuration.label ∧
  represents state.modelState state.lastToken configuration.counters configuration.output ∧
  state.outputCount = configuration.output

/--
A compiled transformer simulates a counter machine when its representation
predicate is preserved by legal feeds, its greedy decision chooses the
machine transition, and stopping/output tokens match the machine semantics.
-/
structure Simulates
    (machine : CounterMachine Counter Label)
    (inputCounter : Counter)
    (model : Transformer (MachineToken Counter Label) D H K V Hidden)
    (convention : DecodingConvention (MachineToken Counter Label))
    (represents : model.State → MachineToken Counter Label → Counter → Nat → Prop) : Prop where
  /-- Prompt initialization: BOS followed by unary input establishes the machine's initial state. -/
  start_spec :
    ∀ input,
      SimRel machine model represents
        (initialConfiguration machine inputCounter input)
        (Decoder.start model convention .bos (List.replicate input .input))
  /-- Feeding a legal transition token updates the route-specific representation invariant. -/
  feed_spec :
    ∀ {state last counters output} (token : MachineToken Counter Label),
      represents state last counters output →
      Operation.Legal (token.operation inputCounter) counters →
      token ≠ .bos →
      represents (model.feed state token) token
        (Operation.apply (token.operation inputCounter) counters)
        (output + if token.isOutput then 1 else 0)
  /-- Every machine transition token is a strict winner of the current transformer's logits. -/
  decide_spec :
    ∀ {state last counters output} (token : MachineToken Counter Label),
      represents state last counters output →
      nextToken machine
        { label := last.label machine.start
          counters := counters
          output := output } = some token →
      StrictWinner
        (model.logits state)
        token
  /-- Decoder stop tokens agree exactly with halt instructions. -/
  stop_spec :
    ∀ token,
      convention.isStop token = true ↔
        machine.instruction (token.label machine.start) = .halt
  /-- Only emit operations count as generated output. -/
  output_spec :
    ∀ token,
      convention.isOutput token = token.isOutput

variable {machine : CounterMachine Counter Label}
  {inputCounter : Counter}
  {model : Transformer (MachineToken Counter Label) D H K V Hidden}
  {convention : DecodingConvention (MachineToken Counter Label)}
  {represents : model.State → MachineToken Counter Label → Counter → Nat → Prop}

/-- If the route-specific simulation contracts hold, one machine step is one decoder step. -/
theorem respects (simulation : Simulates
    (Counter := Counter) (Label := Label)
    (D := D) (H := H) (K := K) (V := V) (Hidden := Hidden)
    machine inputCounter model convention represents) :
    StateTransition.Respects
      (AINew.Machine.Counter.step machine)
      (Decoder.step model convention)
      (SimRel machine model represents) := by
  intro configuration state relation
  rcases relation with ⟨labelAgreement, representation, outputAgreement⟩
  rw [step_eq_nextToken machine inputCounter configuration]
  cases next : nextToken machine configuration with
  | none =>
      have halted : machine.instruction configuration.label = .halt :=
        (nextToken_eq_none_iff_halt machine configuration).mp next
      have stopToken : convention.isStop state.lastToken = true :=
        (simulation.stop_spec state.lastToken).2
          (by simpa [labelAgreement] using halted)
      simp [next, Decoder.step, stopToken]
  | some token =>
      have notHalted : machine.instruction configuration.label ≠ .halt := by
        intro halted
        have noToken : nextToken machine configuration = none :=
          (nextToken_eq_none_iff_halt machine configuration).2 halted
        rw [next] at noToken
        cases noToken
      have notStop : convention.isStop state.lastToken ≠ true := by
        intro stopToken
        have halted := (simulation.stop_spec state.lastToken).1 stopToken
        exact notHalted (by simpa [labelAgreement] using halted)
      have stopFalse : convention.isStop state.lastToken = false := by
        cases stopValue : convention.isStop state.lastToken with
        | false => rfl
        | true => exact (notStop stopValue).elim
      have currentNext :
          nextToken machine
            { label := state.lastToken.label machine.start
              counters := configuration.counters
              output := configuration.output } = some token := by
        simpa [labelAgreement] using next
      have strict := simulation.decide_spec (state := state.modelState)
        token representation currentNext
      have greedy :
          greedyArgmax (model.logits state.modelState)
            convention.order convention.fallback = token :=
        greedyArgmax_eq_of_strictWinner
          (model.logits state.modelState) convention.order
          convention.fallback token convention.complete strict
      obtain ⟨legal, notBos, _⟩ :=
        nextToken_operation_legal machine configuration inputCounter next
      let nextState : DecodeState (MachineToken Counter Label) model.State :=
        { modelState := model.feed state.modelState token
          lastToken := token
          outputCount := state.outputCount +
            (if convention.isOutput token then 1 else 0)
          generatedReversed := token :: state.generatedReversed }
      have decoderStep :
          Decoder.step model convention state = some nextState := by
        simp [Decoder.step, stopFalse, greedy, nextState]
      refine ⟨applyToken machine inputCounter configuration token, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_⟩
        · rfl
        · exact simulation.feed_spec token representation legal notBos
        · simp [nextState, applyToken, simulation.output_spec token, outputAgreement]
      · apply Relation.TransGen.single
        simp [decoderStep]

/--
Unbounded run equivalence. If a route proves the one-step specifications,
then the transformer and the counter machine compute the same partial output
function on every unary input.
-/
theorem run_eq
    (simulation : Simulates
      (Counter := Counter) (Label := Label)
      (D := D) (H := H) (K := K) (V := V) (Hidden := Hidden)
      machine inputCounter model convention represents)
    (input : Nat) :
    Decoder.run model convention .bos (List.replicate input .input) =
      AINew.Machine.Counter.runInput machine inputCounter input := by
  have respect := simulation.respects
  have initialRelation := simulation.start_spec input
  ext output
  simp only [Decoder.run, AINew.Machine.Counter.runInput,
    AINew.Machine.Counter.runUntilHalt, Part.mem_map_iff]
  constructor
  · rintro ⟨modelFinal, modelEvaluation, rfl⟩
    obtain ⟨machineFinal, decodedFinal, decoderReach, finalRelation, machineReach⟩ :=
      StateTransition.tr_eval_rev respect initialRelation modelEvaluation
    have finalStateEq : decodedFinal = modelFinal :=
      (StateTransition.eval_maximal modelEvaluation).mp decoderReach
    subst decodedFinal
    have decoderFacts := (StateTransition.mem_eval).mp modelEvaluation
    have decoderStops : Decoder.step model convention modelFinal = none :=
      decoderFacts.2
    have machineStops :
        AINew.Machine.Counter.step machine machineFinal = none := by
      cases machineStep : AINew.Machine.Counter.step machine machineFinal with
      | none => rfl
      | some nextConfiguration =>
          have nextRespect := respect finalRelation
          rw [machineStep] at nextRespect
          rcases nextRespect with ⟨nextDecodeState, _, reach⟩
          rcases Relation.TransGen.head'_iff.1 reach with
            ⟨firstDecodeState, firstStep, _⟩
          simp [decoderStops] at firstStep
    have machineEvaluation :
        machineFinal ∈ StateTransition.eval (AINew.Machine.Counter.step machine)
          (initialConfiguration machine inputCounter input) :=
      StateTransition.mem_eval.mpr ⟨machineReach, machineStops⟩
    exact ⟨machineFinal, machineEvaluation, finalRelation.2.2.symm⟩
  · rintro ⟨machineFinal, machineEvaluation, rfl⟩
    obtain ⟨modelFinal, finalRelation, modelEvaluation⟩ :=
      StateTransition.tr_eval respect initialRelation machineEvaluation
    exact ⟨modelFinal, modelEvaluation, finalRelation.2.2⟩

/-- Halting equivalence follows immediately from the partial-run equality. -/
theorem run_dom
    (simulation : Simulates
      (Counter := Counter) (Label := Label)
      (D := D) (H := H) (K := K) (V := V) (Hidden := Hidden)
      machine inputCounter model convention represents)
    (input : Nat) :
    (Decoder.run model convention .bos (List.replicate input .input)).Dom ↔
      (AINew.Machine.Counter.runInput machine inputCounter input).Dom := by
  rw [simulation.run_eq input]

end AINew.Simulation.Interface
