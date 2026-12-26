import AINew.Machine.Counter

/-!
# Counter-machine moves as autoregressive tokens

A generated token records the destination label and the operation just
performed. The prompt uses BOS followed by unary input tokens. Each input
token increments the designated input counter; generated tokens describe
exactly one subsequent machine transition.
-/

namespace AINew.Machine.Tokens

open AINew.Machine.Counter

universe u

/-- The counter effect carried by one token. -/
inductive Operation (Counter : Type u) where
  | noop
  | increment (counter : Counter)
  | decrement (counter : Counter)
  | emit
  deriving DecidableEq, Repr

namespace Operation

variable {Counter : Type u}

/-- Sum-type encoding of the finite operation vocabulary. -/
def equivSum (Counter : Type u) :
    Operation Counter ≃ Unit ⊕ Counter ⊕ Counter ⊕ Unit where
  toFun
    | .noop => .inl ()
    | .increment counter => .inr (.inl counter)
    | .decrement counter => .inr (.inr (.inl counter))
    | .emit => .inr (.inr (.inr ()))
  invFun
    | .inl _ => .noop
    | .inr (.inl counter) => .increment counter
    | .inr (.inr (.inl counter)) => .decrement counter
    | .inr (.inr (.inr _)) => .emit
  left_inv := by
    intro operation
    cases operation <;> rfl
  right_inv := by
    intro value
    cases value with
    | inl unit => cases unit; rfl
    | inr value =>
      cases value with
      | inl counter => rfl
      | inr value =>
        cases value with
        | inl counter => rfl
        | inr unit => cases unit; rfl

instance [Fintype Counter] : Fintype (Operation Counter) :=
  Fintype.ofEquiv _ (equivSum Counter).symm

/-- The one-hot key written by an increment/decrement operation. -/
def key [DecidableEq Counter] (operation : Operation Counter) : Counter → ℚ :=
  fun index =>
    match operation with
    | .increment counter => if index = counter then 1 else 0
    | .decrement counter => if index = counter then 1 else 0
    | .noop => 0
    | .emit => 0

/-- The signed value written by an operation. -/
def sign : Operation Counter → ℚ
  | .increment _ => 1
  | .decrement _ => -1
  | .noop => 0
  | .emit => 0

/-- Apply the operation to an abstract counter store. -/
def apply [DecidableEq Counter]
    (operation : Operation Counter) (counters : Counter → Nat) : Counter → Nat :=
  match operation with
  | .increment counter => Function.update counters counter (counters counter + 1)
  | .decrement counter => Function.update counters counter (counters counter - 1)
  | .noop => counters
  | .emit => counters

/-- Decrement is legal only when its counter is positive. -/
def Legal (operation : Operation Counter) (counters : Counter → Nat) : Prop :=
  match operation with
  | .decrement counter => 0 < counters counter
  | _ => True

/-- Whether this operation contributes one unit to the output. -/
def isOutput : Operation Counter → Bool
  | .emit => true
  | _ => false

@[simp] theorem key_increment [DecidableEq Counter]
    (counter index : Counter) :
    key (.increment counter) index = if index = counter then 1 else 0 := rfl

@[simp] theorem key_decrement [DecidableEq Counter]
    (counter index : Counter) :
    key (.decrement counter) index = if index = counter then 1 else 0 := rfl

@[simp] theorem sign_increment (counter : Counter) :
    sign (.increment counter) = 1 := rfl

@[simp] theorem sign_decrement (counter : Counter) :
    sign (.decrement counter) = -1 := rfl



/-- Exact rational effect of an operation on each counter slot. -/
theorem apply_cast [DecidableEq Counter]
    (operation : Operation Counter) (counters : Counter → Nat)
    (legal : Legal operation counters) (index : Counter) :
    (apply operation counters index : ℚ) =
      (counters index : ℚ) + sign operation * key operation index := by
  cases operation with
  | noop =>
      simp [apply, sign, key]
  | increment counter =>
      by_cases same : index = counter
      · subst index
        simp [apply, sign, key]
      · simp [apply, sign, key, same]
  | decrement counter =>
      have positive : 0 < counters counter := legal
      by_cases same : index = counter
      · subst index
        have one_le : 1 ≤ counters counter :=
          Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt positive)
        simp [apply, sign, key, Function.update, Nat.cast_sub one_le]
      · simp [apply, sign, key, same]
  | emit =>
      simp [apply, sign, key]

end Operation

/-- Vocabulary: BOS, unary input, and one transition token per destination/op pair. -/
inductive MachineToken (Counter Label : Type u) where
  | bos
  | input
  | step (label : Label) (operation : Operation Counter)
  deriving DecidableEq, Repr

namespace MachineToken

variable {Counter Label : Type u}

/-- Sum-type encoding of the finite token vocabulary. -/
def equivSum (Counter Label : Type u) :
    MachineToken Counter Label ≃ Unit ⊕ Unit ⊕ (Label × Operation Counter) where
  toFun
    | .bos => .inl ()
    | .input => .inr (.inl ())
    | .step label operation => .inr (.inr (label, operation))
  invFun
    | .inl _ => .bos
    | .inr (.inl _) => .input
    | .inr (.inr (label, operation)) => .step label operation
  left_inv := by
    intro token
    cases token <;> rfl
  right_inv := by
    intro value
    cases value with
    | inl unit => cases unit; rfl
    | inr value =>
      cases value with
      | inl unit => cases unit; rfl
      | inr pair => cases pair; rfl

instance [Fintype Counter] [Fintype Label] :
    Fintype (MachineToken Counter Label) :=
  Fintype.ofEquiv _ (equivSum Counter Label).symm

/-- A fixed finite token order used by deterministic greedy decoding. -/
def allTokens [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label] :
    List (MachineToken Counter Label) :=
  Finset.univ.toList

/-- Every machine token occurs in the canonical finite token order. -/
theorem mem_allTokens [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (token : MachineToken Counter Label) :
    token ∈ allTokens (Counter := Counter) (Label := Label) := by
  simp [allTokens]

/-- The label represented by the most recently read token. -/
def label (start : Label) : MachineToken Counter Label → Label
  | .bos => start
  | .input => start
  | .step label _ => label

/-- The operation performed by a token. Input tokens increment the designated input counter. -/
def operation (inputCounter : Counter) : MachineToken Counter Label → Operation Counter
  | .bos => .noop
  | .input => .increment inputCounter
  | .step _ operation => operation

/-- Whether this token counts as output. Prompt tokens never count as output. -/
def isOutput : MachineToken Counter Label → Bool
  | .step _ .emit => true
  | _ => false

end MachineToken

variable {Counter Label : Type u}

/-- The machine's next token, or none exactly when its current instruction is halt. -/
def nextToken (machine : CounterMachine Counter Label)
    (configuration : Configuration Counter Label) :
    Option (MachineToken Counter Label) :=
  match machine.instruction configuration.label with
  | .increment counter next =>
      some (.step next (.increment counter))
  | .zeroOrDecrement counter zeroBranch positiveBranch =>
      if configuration.counters counter = 0 then
        some (.step zeroBranch .noop)
      else
        some (.step positiveBranch (.decrement counter))
  | .emit next =>
      some (.step next .emit)
  | .halt => none

/-- A token is a stop token exactly when its label points to a halt instruction. -/
def isStopToken (machine : CounterMachine Counter Label)
    (token : MachineToken Counter Label) : Bool :=
  match machine.instruction (token.label machine.start) with
  | .halt => true
  | _ => false

/-- Transition-token output classification. -/
def isOutputToken (token : MachineToken Counter Label) : Bool :=
  token.isOutput

/-- Apply a generated transition token to a machine configuration. -/
def applyToken [DecidableEq Counter]
    (machine : CounterMachine Counter Label)
    (inputCounter : Counter)
    (configuration : Configuration Counter Label)
    (token : MachineToken Counter Label) : Configuration Counter Label :=
  { label := token.label machine.start
    counters := (token.operation inputCounter).apply configuration.counters
    output := configuration.output +
      (if token.isOutput then 1 else 0) }

/-- The transition-token function is absent exactly at halt. -/
theorem nextToken_eq_none_iff_halt
    (machine : CounterMachine Counter Label)
    (configuration : Configuration Counter Label) :
    nextToken machine configuration = none ↔
      machine.instruction configuration.label = .halt := by
  cases h : machine.instruction configuration.label <;>
    simp [nextToken, h]

/-- Every token returned by nextToken describes a legal operation. -/
theorem nextToken_operation_legal [DecidableEq Counter]
    (machine : CounterMachine Counter Label)
    (configuration : Configuration Counter Label)
    (inputCounter : Counter)
    {token : MachineToken Counter Label}
    (h : nextToken machine configuration = some token) :
    (token.operation inputCounter).Legal
      configuration.counters ∧ token ≠ .bos ∧ token ≠ .input := by
  cases instruction : machine.instruction configuration.label with
  | increment counter next =>
      simp [nextToken, instruction] at h
      cases h
      exact ⟨trivial, by simp, by simp⟩
  | zeroOrDecrement counter zeroBranch positiveBranch =>
      by_cases zero : configuration.counters counter = 0
      · simp [nextToken, instruction, zero] at h
        cases h
        exact ⟨trivial, by simp, by simp⟩
      · have positive : 0 < configuration.counters counter :=
          Nat.pos_of_ne_zero zero
        simp [nextToken, instruction, zero] at h
        cases h
        exact ⟨positive, by simp, by simp⟩
  | emit next =>
      simp [nextToken, instruction] at h
      cases h
      exact ⟨trivial, by simp, by simp⟩
  | halt =>
      simp [nextToken, instruction] at h

/-- One counter-machine step is exactly the effect of its generated transition token. -/
theorem step_eq_nextToken [DecidableEq Counter]
    (machine : CounterMachine Counter Label)
    (inputCounter : Counter)
    (configuration : Configuration Counter Label) :
    AINew.Machine.Counter.step machine configuration =
      (nextToken machine configuration).map
        (applyToken machine inputCounter configuration) := by
  cases instruction : machine.instruction configuration.label with
  | increment counter next =>
      simp [AINew.Machine.Counter.step, nextToken, applyToken,
        MachineToken.label, MachineToken.operation, MachineToken.isOutput, Operation.apply,
        Operation.isOutput, instruction]
  | zeroOrDecrement counter zeroBranch positiveBranch =>
      by_cases zero : configuration.counters counter = 0
      · simp [AINew.Machine.Counter.step, nextToken, applyToken,
          MachineToken.label, MachineToken.operation, MachineToken.isOutput, Operation.apply,
          Operation.isOutput, instruction, zero]
      · simp [AINew.Machine.Counter.step, nextToken, applyToken,
          MachineToken.label, MachineToken.operation, MachineToken.isOutput, Operation.apply,
          Operation.isOutput, instruction, zero]
  | emit next =>
      simp [AINew.Machine.Counter.step, nextToken, applyToken,
        MachineToken.label, MachineToken.operation, MachineToken.isOutput, Operation.apply,
        Operation.isOutput, instruction]
  | halt =>
      simp [AINew.Machine.Counter.step, nextToken, instruction]

end AINew.Machine.Tokens
