import Mathlib.Computability.StateTransition
import Mathlib.Data.Part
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

/-- A strict winner has a score larger than every distinct candidate. -/
def StrictWinner {Token : Type u} (scores : Token → ℚ) (winner : Token) : Prop :=
  ∀ candidate, candidate ≠ winner → scores candidate < scores winner

/-! ## Greedy argmax correctness -/

/-- A strict winner in a complete finite token order is the greedy argmax. -/
theorem greedyArgmax_eq_of_strictWinner {Token : Type u}
    (scores : Token → ℚ) (order : List Token) (fallback winner : Token)
    (complete : ∀ token, token ∈ order)
    (strict : ∀ candidate, candidate ≠ winner → scores candidate < scores winner) :
    greedyArgmax scores order fallback = winner := by
  let choose : Token → Token → Token :=
    fun best candidate =>
      if scores best < scores candidate then candidate else best
  have keep : ∀ tokens : List Token, tokens.foldl choose winner = winner := by
    intro tokens
    induction tokens with
    | nil => rfl
    | cons head tail ih =>
        by_cases headEq : head = winner
        · subst head
          simp [choose, ih]
        · have lower : scores head < scores winner := strict head headEq
          have notHigher : ¬ scores winner < scores head :=
            not_lt_of_ge (le_of_lt lower)
          simp [choose, notHigher, ih]
  have search : ∀ (tokens : List Token) (initial : Token),
      winner ∈ tokens → initial ≠ winner →
      tokens.foldl choose initial = winner := by
    intro tokens
    induction tokens with
    | nil =>
        intro initial memberOfTokens _
        simp at memberOfTokens
    | cons head tail ih =>
        intro initial memberOfTokens initialNe
        by_cases headEq : head = winner
        · subst head
          have initialLt : scores initial < scores winner := strict initial initialNe
          calc
            (winner :: tail).foldl choose initial =
                tail.foldl choose (choose initial winner) := rfl
            _ = tail.foldl choose winner := by simp [choose, initialLt]
            _ = winner := keep tail
        · have memberTail : winner ∈ tail := by
            simp only [List.mem_cons] at memberOfTokens
            rcases memberOfTokens with equal | inTail
            · exact False.elim (headEq equal.symm)
            · exact inTail
          have nextNe : choose initial head ≠ winner := by
            unfold choose
            split_ifs with higher
            · exact headEq
            · exact initialNe
          calc
            (head :: tail).foldl choose initial =
                tail.foldl choose (choose initial head) := rfl
            _ = winner := ih (choose initial head) memberTail nextNe
  cases order with
  | nil =>
      have impossible := complete winner
      simp at impossible
  | cons first rest =>
      change rest.foldl choose first = winner
      by_cases firstEq : first = winner
      · subst first
        exact keep rest
      · have memberRest : winner ∈ rest := by
          have memberOrder := complete winner
          simp only [List.mem_cons] at memberOrder
          rcases memberOrder with equal | inRest
          · exact False.elim (firstEq equal.symm)
          · exact inRest
        exact search rest first memberRest firstEq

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

/-- Unbounded greedy decoding. The result is defined exactly when the decoder reaches a stop token. -/
def run (model : Transformer Token D H K V Hidden)
    (convention : DecodingConvention Token)
    (first : Token) (rest : List Token) : Part Nat :=
  (StateTransition.eval (step model convention)
    (start model convention first rest)).map DecodeState.outputCount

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
