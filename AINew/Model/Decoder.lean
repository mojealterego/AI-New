import AINew.Model.Transformer

/-!
# Greedy autoregressive decoder

The decoder reads a nonempty prompt from left to right. At each generation
step it stops if the last token is a stop token; otherwise it selects the
highest-scoring token, resolving ties by the first token in a fixed order,
feeds that discrete token back into the transformer, and updates the output
counter only when the generated token is marked as output.

The decoder performs no computation beyond the model forward pass and token
selection. The bounded evaluator reports fuel exhaustion separately from
genuine stopping; it does not decide nontermination.
-/

namespace AINew.Model.Decoder

open AINew.Model.Transformer

universe u

/-- Deterministic greedy argmax; ties remain with the earliest token in order. -/
def greedyArgmax {Token : Type u}
    (scores : Token → ℚ) (order : List Token) (fallback : Token) : Token :=
  match order with
  | [] => fallback
  | first :: rest =>
      rest.foldl
        (fun best candidate =>
          if scores best < scores candidate then candidate else best)
        first

/-- Decoding policy: fixed token order, stop predicate and output predicate. -/
structure DecodingConvention (Token : Type u) where
  order : List Token
  fallback : Token
  complete : ∀ token, token ∈ order
  isStop : Token → Bool
  isOutput : Token → Bool

/-- State after the prompt has been read or after a generated token is fed back. -/
structure DecodeState (Token : Type u) (ModelState : Type u) where
  modelState : ModelState
  lastToken : Token
  outputCount : Nat
  generatedReversed : List Token

/-- Result of a bounded decoder run. -/
inductive BoundedDecodeResult (State : Type u) where
  | stopped (finalState : State)
  | fuelExhausted (currentState : State)

namespace Decoder

variable {Token D H K V Hidden : Type u}

variable [Fintype D] [Fintype H] [Fintype K] [DecidableEq K]
  [Fintype V] [Fintype Hidden]

/-- Feed a nonempty prompt, represented by its first token and remaining tokens. -/
def start (model : Transformer Token D H K V Hidden)
    (convention : DecodingConvention Token)
    (first : Token) (rest : List Token) :
    DecodeState Token model.State :=
  let prompt := first :: rest
  let state := prompt.foldl (fun current token => model.feed current token) model.initialState
  let last := rest.foldl (fun _ token => token) first
  { modelState := state
    lastToken := last
    outputCount := 0
    generatedReversed := [] }

/-- One greedy decoding step. A stop token prevents generation. -/
def step (model : Transformer Token D H K V Hidden)
    (convention : DecodingConvention Token)
    (state : DecodeState Token model.State) :
    Option (DecodeState Token model.State) :=
  if convention.isStop state.lastToken then
    none
  else
    let token := greedyArgmax (model.logits state.modelState)
      convention.order convention.fallback
    let nextState := model.feed state.modelState token
    some
      { modelState := nextState
        lastToken := token
        outputCount := state.outputCount +
          (if convention.isOutput token then 1 else 0)
        generatedReversed := token :: state.generatedReversed }

/-- Run at most fuel generation steps without conflating exhaustion with halting. -/
def runFuel (model : Transformer Token D H K V Hidden)
    (convention : DecodingConvention Token) :
    Nat → DecodeState Token model.State → BoundedDecodeResult (DecodeState Token model.State)
  | 0, state =>
      if convention.isStop state.lastToken then
        .stopped state
      else
        .fuelExhausted state
  | fuel + 1, state =>
      match step model convention state with
      | none => .stopped state
      | some nextState => runFuel model convention fuel nextState

end Decoder

/-- Generated tokens in chronological order. -/
def DecodeState.generated {Token ModelState : Type u}
    (state : DecodeState Token ModelState) : List Token :=
  state.generatedReversed.reverse

end AINew.Model.Decoder
