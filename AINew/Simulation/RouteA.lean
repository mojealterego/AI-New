import AINew.Model.Decoder
import AINew.Machine.Tokens

/-!
# Route A: vanilla linear-attention construction

The construction uses one vanilla attention head. Its memory has one scalar
slot per counter. Increment/decrement tokens write a one-hot key and a signed
value, so each slot stores the corresponding counter. A query selects the
counter tested by the current instruction. A residual ReLU unit detects zero,
and the unembedding turns that signal into a strict greedy winner.

This module defines the compiler structure and the exact abstract scoring
law. The end-to-end state-representation theorem and its connection to the
compiled matrix products are the next proof obligations.
-/

namespace AINew.Simulation.RouteA

open AINew.Machine.Counter

open AINew.Model.LinearAttention
open AINew.Model.Nonlinear
open AINew.Model.Transformer
open AINew.Machine.Tokens

universe u

/-- Coordinates of the Route-A residual stream. -/
inductive Coordinate (Counter Label : Type u) where
  | label (value : Label)
  | counter (value : Counter)
  | sign
  | readout
  | zeroTest (value : Label)
  deriving DecidableEq, Repr

namespace Coordinate

variable {Counter Label : Type u}

/-- Sum-type encoding used to construct the finite coordinate instance. -/
def equivSum (Counter Label : Type u) :
    Coordinate Counter Label ≃ Label ⊕ Counter ⊕ Unit ⊕ Unit ⊕ Label where
  toFun
    | .label value => .inl value
    | .counter value => .inr (.inl value)
    | .sign => .inr (.inr (.inl ()))
    | .readout => .inr (.inr (.inr (.inl ())))
    | .zeroTest value => .inr (.inr (.inr (.inr value)))
  invFun
    | .inl value => .label value
    | .inr (.inl value) => .counter value
    | .inr (.inr (.inl _)) => .sign
    | .inr (.inr (.inr (.inl _))) => .readout
    | .inr (.inr (.inr (.inr value))) => .zeroTest value
  left_inv := by
    intro coordinate
    cases coordinate <;> rfl
  right_inv := by
    intro value
    cases value with
    | inl value => rfl
    | inr value =>
      cases value with
      | inl value => rfl
      | inr value =>
        cases value with
        | inl unit => cases unit; rfl
        | inr value =>
          cases value with
          | inl unit => cases unit; rfl
          | inr value => rfl

instance [Fintype Counter] [Fintype Label] :
    Fintype (Coordinate Counter Label) :=
  Fintype.ofEquiv _ (equivSum Counter Label).symm

/-- Split a finite sum over all residual coordinates into its five coordinate families. -/
theorem sum_eq [Fintype Counter] [Fintype Label]
    (function : Coordinate Counter Label → ℚ) :
    (∑ coordinate : Coordinate Counter Label, function coordinate) =
      (∑ label : Label, function (.label label)) +
      (∑ counter : Counter, function (.counter counter)) +
      function .sign + function .readout +
      (∑ label : Label, function (.zeroTest label)) := by
  rw [← (equivSum Counter Label).symm.sum_comp function]
  simp only [Fintype.sum_sum_type, equivSum, Equiv.coe_fn_symm_mk,
    Finset.univ_unique, Finset.sum_singleton]
  ring

end Coordinate

variable {Counter Label : Type u}

/-- Counter tested by the instruction at a label, if that instruction is a zero/decrement test. -/
def testedCounter (machine : CounterMachine Counter Label) (label : Label) : Option Counter :=
  match machine.instruction label with
  | .zeroOrDecrement counter _ _ => some counter
  | _ => none

/-- The transition token for the zero branch of the instruction at a label. -/
def zeroBranchToken (machine : CounterMachine Counter Label)
    (label : Label) : Option (MachineToken Counter Label) :=
  match machine.instruction label with
  | .increment counter next => some (.step next (.increment counter))
  | .zeroOrDecrement _ zeroBranch _ => some (.step zeroBranch .noop)
  | .emit next => some (.step next .emit)
  | .halt => none

/-- The transition token for the positive branch of the instruction at a label. -/
def positiveBranchToken (machine : CounterMachine Counter Label)
    (label : Label) : Option (MachineToken Counter Label) :=
  match machine.instruction label with
  | .increment counter next => some (.step next (.increment counter))
  | .zeroOrDecrement counter _ positiveBranch =>
      some (.step positiveBranch (.decrement counter))
  | .emit next => some (.step next .emit)
  | .halt => none

/-- The value read by the Route-A query; zero when the current instruction is not a test. -/
def testValue (machine : CounterMachine Counter Label)
    (label : Label) (counters : Counter → Nat) : Nat :=
  match testedCounter machine label with
  | some counter => counters counter
  | none => 0

/-- ReLU distinguishes a zero natural counter from every positive natural counter. -/
theorem relu_zero_test (counter : Nat) :
    relu (1 - (counter : ℚ)) = if counter = 0 then 1 else 0 := by
  by_cases zero : counter = 0
  · simp [zero, relu]
  · have positive : (1 : ℚ) ≤ (counter : ℚ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr zero)
    rw [relu_of_nonpos (by linarith)]
    simp [zero]

/-- Reading a one-hot query returns the selected counter slot; a zero query returns zero. -/
theorem readSelectedCounter [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label)
    (label : Label) (state : Matrix Unit Counter) :
    matrixVectorProduct state
      (fun counter =>
        if testedCounter machine label = some counter then 1 else 0) () =
      match testedCounter machine label with
      | none => 0
      | some selected => state () selected := by
  cases h : testedCounter machine label <;>
    simp [matrixVectorProduct, h]

/-- The ReLU zero-test feature is one exactly at the active label with a zero tested counter. -/
def zeroFeature [DecidableEq Label] (machine : CounterMachine Counter Label)
    (label : Label) (counters : Counter → Nat) (candidate : Label) : ℚ :=
  if candidate = label ∧ testValue machine label counters = 0 then 1 else 0

/-- The abstract zero-test feature is exactly the ReLU gadget used by the FFN. -/
theorem zeroFeature_eq_relu [DecidableEq Label]
    (machine : CounterMachine Counter Label)
    (label : Label) (counters : Counter → Nat) (candidate : Label) :
    zeroFeature machine label counters candidate =
      relu ((if candidate = label then (1 : ℚ) else 0) -
        (testValue machine label counters : ℚ)) := by
  by_cases current : candidate = label
  · subst candidate
    simp [zeroFeature, relu_zero_test]
  · have nonpositive :
        (0 : ℚ) - (testValue machine label counters : ℚ) ≤ 0 := by
      exact sub_nonpos.mpr (Nat.cast_nonneg _)
    simp [zeroFeature, current, relu_of_nonpos nonpositive]

/-- The exact Route-A logit formula: positive branch plus the signed zero-branch correction. -/
def score [Fintype Label] [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label)
    (label : Label) (counters : Counter → Nat)
    (candidate : MachineToken Counter Label) : ℚ :=
  (if positiveBranchToken machine label = some candidate then 1 else 0) +
    ∑ currentLabel : Label,
      zeroFeature machine label counters currentLabel *
        ((if zeroBranchToken machine currentLabel = some candidate then 1 else 0) -
         (if positiveBranchToken machine currentLabel = some candidate then 1 else 0))

/-- A score vector has a strict winner when every other token scores strictly lower. -/
def StrictWinner {Token : Type u} (scores : Token → ℚ) (winner : Token) : Prop :=
  ∀ candidate, candidate ≠ winner → scores candidate < scores winner

/-- The Route-A score is exactly one for the machine's next token and zero for every other token. -/
theorem score_eq_nextToken [Fintype Label] [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label)
    (label : Label) (counters : Counter → Nat)
    (candidate : MachineToken Counter Label) :
    score machine label counters candidate =
      if nextToken machine
        { label := label, counters := counters, output := 0 } = some candidate then 1 else 0 := by
  cases instruction : machine.instruction label with
  | increment counter next =>
      simp [score, zeroFeature, testValue, testedCounter, zeroBranchToken,
        positiveBranchToken, nextToken, instruction]
  | zeroOrDecrement counter zeroBranch positiveBranch =>
      by_cases zero : counters counter = 0
      · simp [score, zeroFeature, testValue, testedCounter, zeroBranchToken,
          positiveBranchToken, nextToken, instruction, zero]
      · simp [score, zeroFeature, testValue, testedCounter, zeroBranchToken,
          positiveBranchToken, nextToken, instruction, zero]
  | emit next =>
      simp [score, zeroFeature, testValue, testedCounter, zeroBranchToken,
        positiveBranchToken, nextToken, instruction]
  | halt =>
      simp [score, zeroFeature, testValue, testedCounter, zeroBranchToken,
        positiveBranchToken, nextToken, instruction]

/-- Every non-halting Route-A configuration has a strict greedy winner. -/
theorem score_strictWinner [Fintype Label] [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label)
    (label : Label) (counters : Counter → Nat)
    {winner : MachineToken Counter Label}
    (next : nextToken machine
      { label := label, counters := counters, output := 0 } = some winner) :
    StrictWinner (score machine label counters) winner := by
  intro candidate different
  have candidateScore : score machine label counters candidate = 0 := by
    rw [score_eq_nextToken]
    simp [next, different]
  have winnerScore : score machine label counters winner = 1 := by
    rw [score_eq_nextToken]
    simp [next]
  rw [candidateScore, winnerScore]
  norm_num

/-- Embed a token as its label indicator, one-hot key and signed value. -/
def embedding [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (token : MachineToken Counter Label) :
    Vec (Coordinate Counter Label) :=
  fun coordinate =>
    match coordinate with
    | .label label =>
        if token.label machine.start = label then 1 else 0
    | .counter counter => (token.operation inputCounter).key counter
    | .sign => (token.operation inputCounter).sign
    | .readout => 0
    | .zeroTest _ => 0

/-- The Route-A vanilla head: queries tested counters, writes one-hot keys and signed values. -/
def attentionHead [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter) :
    AttentionHead (Coordinate Counter Label) Counter Unit where
  queryWeights := fun counter coordinate =>
    match coordinate with
    | .label label =>
        if testedCounter machine label = some counter then 1 else 0
    | _ => 0
  keyWeights := fun counter coordinate =>
    match coordinate with
    | .counter selected => if selected = counter then 1 else 0
    | _ => 0
  valueWeights := fun _ coordinate =>
    match coordinate with
    | .sign => 1
    | _ => 0
  outputWeights := fun coordinate _ =>
    match coordinate with
    | .readout => 1
    | _ => 0
  mode := .vanilla
  decayGate := Gate.constant 1
  writeGate := Gate.constant 1

/-! ## Projection laws for the compiled head -/

/-- The compiled key projection is exactly the token's one-hot counter key. -/
theorem keyProjection [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (token : MachineToken Counter Label) :
    matrixVectorProduct
      (attentionHead machine inputCounter).keyWeights
      (embedding machine inputCounter token) =
      (token.operation inputCounter).key := by
  funext selected
  rw [Coordinate.sum_eq]
  simp [matrixVectorProduct, embedding, Operation.key]

/-- The compiled value projection is exactly the token's signed write value. -/
theorem valueProjection [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (token : MachineToken Counter Label) :
    matrixVectorProduct
      (attentionHead machine inputCounter).valueWeights
      (embedding machine inputCounter token) =
      fun _ : Unit => (token.operation inputCounter).sign := by
  funext unit
  rw [Coordinate.sum_eq]
  simp [matrixVectorProduct, embedding, Operation.sign]

/-- The compiled query projection selects exactly the counter tested at the token's label. -/
theorem queryProjection [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (token : MachineToken Counter Label) :
    matrixVectorProduct
      (attentionHead machine inputCounter).queryWeights
      (embedding machine inputCounter token) =
      fun counter =>
        if testedCounter machine (token.label machine.start) = some counter then 1 else 0 := by
  funext selected
  rw [Coordinate.sum_eq]
  simp [matrixVectorProduct, embedding]


/-! ## Memory-state simulation for a single Route-A write -/

/-- One vanilla head write updates each RAM slot by the signed token operation. -/
theorem headWrite_state [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : Memory Counter Unit) (counters : Counter → Nat)
    (memoryRepresents : ∀ counter,
      memory.state () counter = (counters counter : ℚ))
    (token : MachineToken Counter Label)
    (legal : Operation.Legal (token.operation inputCounter) counters)
    (selected : Counter) :
    ((attentionHead machine inputCounter).write memory
      (embedding machine inputCounter token)).state () selected =
      (Operation.apply (token.operation inputCounter) counters selected : ℚ) := by
  change
    (linearWrite memory
      (matrixVectorProduct (attentionHead machine inputCounter).keyWeights
        (embedding machine inputCounter token))
      (matrixVectorProduct (attentionHead machine inputCounter).valueWeights
        (embedding machine inputCounter token))).state () selected = _
  rw [linearWrite_state, keyProjection, valueProjection, memoryRepresents selected]
  exact (Operation.apply_cast (token.operation inputCounter) counters legal selected).symm

/-- After a legal write, the vanilla attention readout equals the tested machine counter. -/
theorem headReadout_testValue [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : Memory Counter Unit) (counters : Counter → Nat)
    (memoryRepresents : ∀ counter,
      memory.state () counter = (counters counter : ℚ))
    (token : MachineToken Counter Label)
    (legal : Operation.Legal (token.operation inputCounter) counters) :
    ((attentionHead machine inputCounter).readout
      ((attentionHead machine inputCounter).write memory
        (embedding machine inputCounter token))
      (embedding machine inputCounter token)) () =
      (testValue machine (token.label machine.start)
        (Operation.apply (token.operation inputCounter) counters) : ℚ) := by
  have memoryAfter : ∀ counter,
      ((attentionHead machine inputCounter).write memory
        (embedding machine inputCounter token)).state () counter =
        (Operation.apply (token.operation inputCounter) counters counter : ℚ) := by
    intro counter
    exact headWrite_state machine inputCounter memory counters
      memoryRepresents token legal counter
  change matrixVectorProduct
      ((attentionHead machine inputCounter).write memory
        (embedding machine inputCounter token)).state
      (matrixVectorProduct (attentionHead machine inputCounter).queryWeights
        (embedding machine inputCounter token)) () = _
  rw [queryProjection]
  have selectedRead := readSelectedCounter machine
    (token.label machine.start)
    ((attentionHead machine inputCounter).write memory
      (embedding machine inputCounter token)).state
  rw [selectedRead]
  simp only [memoryAfter]
  cases h : testedCounter machine (token.label machine.start) with
  | none => simp [testValue, h]
  | some selected => simp [testValue, h]

/-! ## Output projections and the Route-A feed-forward gadget -/

/-- The output projection places a head's scalar readout only in the readout coordinate. -/
theorem projectedRead_shape [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : Memory Counter Unit) (input : Vec (Coordinate Counter Label)) :
    (attentionHead machine inputCounter).projectedRead memory input =
      fun coordinate =>
        if coordinate = .readout then
          (attentionHead machine inputCounter).readout memory input ()
        else 0 := by
  funext coordinate
  simp [AttentionHead.projectedRead, attentionHead, matrixVectorProduct]



/-- The Route-A FFN computes ReLU(label-indicator minus attention readout). -/
def feedForward [DecidableEq Label] :
    FeedForward (Coordinate Counter Label) Label where
  firstWeights := fun label coordinate =>
    match coordinate with
    | .label selected => if selected = label then 1 else 0
    | .readout => -1
    | _ => 0
  firstBias := fun _ => 0
  secondWeights := fun coordinate label =>
    match coordinate with
    | .zeroTest selected => if selected = label then 1 else 0
    | _ => 0
  secondBias := fun _ => 0

/-- The Route-A feed-forward network writes the ReLU zero-test features and no other values. -/
theorem feedForward_apply_shape [Fintype Counter] [Fintype Label]
    [DecidableEq Label]
    (input : Vec (Coordinate Counter Label)) :
    (feedForward (Counter := Counter) (Label := Label)).apply input =
      fun coordinate =>
        match coordinate with
        | .zeroTest label => relu (input (.label label) - input .readout)
        | _ => 0 := by
  funext coordinate
  cases coordinate <;>
    simp [FeedForward.apply, FeedForward.hidden, feedForward,
      matrixVectorProduct, Coordinate.sum_eq]

/-! ## The one-layer Route-A forward pass -/

/-- The single layer used by Route A. -/
def routeALayer [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter) :
    Layer (Coordinate Counter Label) Unit Counter Unit Label :=
  { heads := fun _ => attentionHead machine inputCounter
    feedForward := feedForward }

/-- Attention residual after the sole head has written the current token. -/
def routeAAfterAttention [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Unit Counter Unit)
    (token : MachineToken Counter Label) :
    Vec (Coordinate Counter Label) :=
  let input := embedding machine inputCounter token
  let updated := (attentionHead machine inputCounter).write (memory ()) input
  fun coordinate =>
    input coordinate +
      (attentionHead machine inputCounter).projectedRead updated input coordinate

/-- Final residual after the Route-A feed-forward sublayer. -/
def routeAOutput [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Unit Counter Unit)
    (token : MachineToken Counter Label) :
    Vec (Coordinate Counter Label) :=
  let afterAttention := routeAAfterAttention machine inputCounter memory token
  fun coordinate =>
    afterAttention coordinate +
      (feedForward (Counter := Counter) (Label := Label)).apply afterAttention coordinate

/-- The concrete Layer.forward implementation is exactly the one-head Route-A pass. -/
theorem routeALayer_forward_eq [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Unit Counter Unit)
    (token : MachineToken Counter Label) :
    (routeALayer machine inputCounter).forward memory
        (embedding machine inputCounter token) =
      (fun headIndex =>
          (attentionHead machine inputCounter).write
            (memory headIndex) (embedding machine inputCounter token),
       routeAOutput machine inputCounter memory token) := by
  simp [Layer.forward, routeALayer, routeAOutput, routeAAfterAttention,
    Finset.univ_unique, Finset.sum_singleton]

/-! ## Exact residual representation after a Route-A token -/

/-- The residual vector corresponding to a token and the counters after its operation. -/
def residualVector [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (token : MachineToken Counter Label) (counters : Counter → Nat) :
    Vec (Coordinate Counter Label) :=
  fun coordinate =>
    match coordinate with
    | .label label =>
        if token.label machine.start = label then 1 else 0
    | .counter counter => (token.operation inputCounter).key counter
    | .sign => (token.operation inputCounter).sign
    | .readout => (testValue machine (token.label machine.start) counters : ℚ)
    | .zeroTest label =>
        zeroFeature machine (token.label machine.start) counters label

/-- The actual attention-plus-FFN output represents the operation's updated counters. -/
theorem routeAOutput_represents [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Unit Counter Unit) (counters : Counter → Nat)
    (memoryRepresents : ∀ counter,
      (memory ()).state () counter = (counters counter : ℚ))
    (token : MachineToken Counter Label)
    (legal : Operation.Legal (token.operation inputCounter) counters) :
    routeAOutput machine inputCounter memory token =
      residualVector machine inputCounter token
        (Operation.apply (token.operation inputCounter) counters) := by
  have readValue := headReadout_testValue machine inputCounter (memory ())
    counters memoryRepresents token legal
  have projected :
      (attentionHead machine inputCounter).projectedRead
        ((attentionHead machine inputCounter).write (memory ())
          (embedding machine inputCounter token))
        (embedding machine inputCounter token) =
      fun coordinate =>
        if coordinate = .readout then
          (testValue machine (token.label machine.start)
            (Operation.apply (token.operation inputCounter) counters) : ℚ)
        else 0 := by
    rw [projectedRead_shape]
    simp [readValue]
  have afterAttention :
      routeAAfterAttention machine inputCounter memory token =
        fun coordinate =>
          (embedding machine inputCounter token) coordinate +
            (if coordinate = .readout then
              (testValue machine (token.label machine.start)
                (Operation.apply (token.operation inputCounter) counters) : ℚ)
             else 0) := by
    funext coordinate
    simp [routeAAfterAttention, projected]
  unfold routeAOutput
  rw [afterAttention, feedForward_apply_shape]
  funext coordinate
  cases coordinate <;>
    simp [residualVector, embedding, MachineToken.label, Operation.key, Operation.sign,
      zeroFeature_eq_relu]

/-- One complete Route-A layer step updates the RAM memory and computes its residual representation. -/
theorem routeALayer_forward_represents [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Unit Counter Unit) (counters : Counter → Nat)
    (memoryRepresents : ∀ counter,
      (memory ()).state () counter = (counters counter : ℚ))
    (token : MachineToken Counter Label)
    (legal : Operation.Legal (token.operation inputCounter) counters) :
    (∀ selected,
      (((routeALayer machine inputCounter).forward memory
        (embedding machine inputCounter token)).1 ()).state () selected =
        (Operation.apply (token.operation inputCounter) counters selected : ℚ)) ∧
    ((routeALayer machine inputCounter).forward memory
      (embedding machine inputCounter token)).2 =
      residualVector machine inputCounter token
        (Operation.apply (token.operation inputCounter) counters) := by
  have forward := routeALayer_forward_eq machine inputCounter memory token
  constructor
  · intro selected
    rw [forward]
    exact headWrite_state machine inputCounter (memory ()) counters
      memoryRepresents token legal selected
  · rw [forward]
    exact routeAOutput_represents machine inputCounter memory counters
      memoryRepresents token legal

/-- Feeding a discrete token into the compiled transformer performs the same Route-A step. -/
theorem compile_feed_represents [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Unit Counter Unit) (previous : Vec (Coordinate Counter Label))
    (counters : Counter → Nat)
    (memoryRepresents : ∀ counter,
      (memory ()).state () counter = (counters counter : ℚ))
    (token : MachineToken Counter Label)
    (legal : Operation.Legal (token.operation inputCounter) counters) :
    (∀ selected,
      (((compile machine inputCounter).feed (memory, previous) token).1 ()).state () selected =
        (Operation.apply (token.operation inputCounter) counters selected : ℚ)) ∧
    ((compile machine inputCounter).feed (memory, previous) token).2 =
      residualVector machine inputCounter token
        (Operation.apply (token.operation inputCounter) counters) := by
  simpa [Transformer.feed, compile] using
    routeALayer_forward_represents machine inputCounter memory counters
      memoryRepresents token legal

/-- The logit unembedding adds the positive move and the zero-test correction. -/
def unembedding [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) :
    Matrix (MachineToken Counter Label) (Coordinate Counter Label) :=
  fun token coordinate =>
    match coordinate with
    | .label label =>
        if positiveBranchToken machine label = some token then 1 else 0
    | .zeroTest label =>
        (if zeroBranchToken machine label = some token then 1 else 0) -
        (if positiveBranchToken machine label = some token then 1 else 0)
    | _ => 0

/-! ## Logits and strict greedy decision -/

/-- The compiled unembedding applied to the residual representation is exactly Route-A scoring. -/
theorem unembedding_residual_score [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (token : MachineToken Counter Label) (counters : Counter → Nat)
    (candidate : MachineToken Counter Label) :
    matrixVectorProduct (unembedding machine)
      (residualVector machine inputCounter token counters) candidate =
      score machine (token.label machine.start) counters candidate := by
  rw [Coordinate.sum_eq]
  simp [matrixVectorProduct, unembedding, residualVector, score,
    zeroFeature_eq_relu]

/-- One-head, one-layer Route-A transformer. -/
def compile [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter) :
    Transformer (MachineToken Counter Label)
      (Coordinate Counter Label) Unit Counter Unit Label where
  embedding := embedding machine inputCounter
  layer := routeALayer machine inputCounter
  unembedding := unembedding machine


/-- After one legal token feed, the compiled transformer's logits equal the Route-A score. -/
theorem compile_logits_after_step [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Unit Counter Unit) (previous : Vec (Coordinate Counter Label))
    (counters : Counter → Nat)
    (memoryRepresents : ∀ counter,
      (memory ()).state () counter = (counters counter : ℚ))
    (token : MachineToken Counter Label)
    (legal : Operation.Legal (token.operation inputCounter) counters) :
    (compile machine inputCounter).logits
      ((compile machine inputCounter).feed (memory, previous) token) =
      score machine (token.label machine.start)
        (Operation.apply (token.operation inputCounter) counters) := by
  change matrixVectorProduct (unembedding machine)
    (((compile machine inputCounter).feed (memory, previous) token).2) = _
  have fed := compile_feed_represents machine inputCounter memory previous
    counters memoryRepresents token legal
  rw [fed.2]
  funext candidate
  exact unembedding_residual_score machine inputCounter token
    (Operation.apply (token.operation inputCounter) counters) candidate

/-- A legal next machine transition is the unique strict greedy winner of the compiled logits. -/
theorem compile_logits_strictWinner [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Unit Counter Unit) (previous : Vec (Coordinate Counter Label))
    (counters : Counter → Nat)
    (memoryRepresents : ∀ counter,
      (memory ()).state () counter = (counters counter : ℚ))
    (token : MachineToken Counter Label)
    (legal : Operation.Legal (token.operation inputCounter) counters)
    {winner : MachineToken Counter Label}
    (next : nextToken machine
      { label := token.label machine.start
        counters := Operation.apply (token.operation inputCounter) counters
        output := 0 } = some winner) :
    StrictWinner
      ((compile machine inputCounter).logits
        ((compile machine inputCounter).feed (memory, previous) token))
      winner := by
  rw [compile_logits_after_step machine inputCounter memory previous counters
    memoryRepresents token legal]
  exact score_strictWinner machine (token.label machine.start)
    (Operation.apply (token.operation inputCounter) counters) next

/-- Bind a complete finite token order to the machine's stop and output predicates. -/
def decodingConvention (machine : CounterMachine Counter Label)
    (order : List (MachineToken Counter Label))
    (fallback : MachineToken Counter Label)
    (complete : ∀ token, token ∈ order) :
    DecodingConvention (MachineToken Counter Label) where
  order := order
  fallback := fallback
  complete := complete
  isStop := isStopToken machine
  isOutput := isOutputToken

/-- Canonical Route-A decoding convention over the complete finite machine vocabulary. -/
def canonicalDecodingConvention [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) :
    DecodingConvention (MachineToken Counter Label) where
  order := MachineToken.allTokens
  fallback := .bos
  complete := MachineToken.mem_allTokens
  isStop := isStopToken machine
  isOutput := isOutputToken

end AINew.Simulation.RouteA
