import AINew.Simulation.RouteA
import AINew.Simulation.Interface

/-!
# Route B: two delta-rule heads

Route B uses an up head and a down head. Each head writes constant value 1
with strength beta = 1/2 and decay alpha = 1. Its slot stores
1 - 2^(-numberOfWrites), rather than the natural counter itself.

For a tested counter with a increments and b decrements, the machine counter
is c = a - b and the decision value is

  d = 3/2 * up - down - 1/2
    = 2^(-b) - 3/2 * 2^(-a).

The sign is negative exactly when c = 0 and positive when c > 0. The sign
magnitude can be exponentially small, so the shared scoring FFN must preserve
the sign without relying on a fixed positive margin.
-/

namespace AINew.Simulation.RouteB

open AINew.Machine.Counter
open AINew.Machine.Tokens
open AINew.Model.LinearAttention
open AINew.Model.Nonlinear
open AINew.Model.Transformer
open AINew.Model.Decoder
open AINew.Simulation.RouteA

universe u

variable {Counter Label : Type u}

/-! ## Route-specific coordinates -/

/-- Extra memory and readout coordinates used by the two delta heads. -/
inductive ExtraB (Counter : Type u) where
  | one
  | incReg (counter : Counter)
  | decReg (counter : Counter)
  | readUp
  | readDown
  deriving DecidableEq, Repr

namespace ExtraB

/-- Finite sum representation of the extra Route-B coordinates. -/
def equivSum (Counter : Type u) :
    ExtraB Counter ≃ Unit ⊕ Counter ⊕ Counter ⊕ Unit ⊕ Unit where
  toFun
    | .one => .inl ()
    | .incReg counter => .inr (.inl counter)
    | .decReg counter => .inr (.inr (.inl counter))
    | .readUp => .inr (.inr (.inr (.inl ())))
    | .readDown => .inr (.inr (.inr (.inr ())))
  invFun
    | .inl _ => .one
    | .inr (.inl counter) => .incReg counter
    | .inr (.inr (.inl counter)) => .decReg counter
    | .inr (.inr (.inr (.inl _))) => .readUp
    | .inr (.inr (.inr (.inr _))) => .readDown
  left_inv := by
    intro extra
    cases extra <;> rfl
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
        | inr value =>
          cases value with
          | inl unit => cases unit; rfl
          | inr unit => cases unit; rfl

instance [Fintype Counter] : Fintype (ExtraB Counter) :=
  Fintype.ofEquiv _ (equivSum Counter).symm

/-- Decompose a finite sum over all extra Route-B coordinates. -/
theorem sum_eq [Fintype Counter] (f : ExtraB Counter → ℚ) :
    (∑ extra : ExtraB Counter, f extra) =
      f .one + (∑ counter : Counter, f (.incReg counter)) +
        (∑ counter : Counter, f (.decReg counter)) + f .readUp + f .readDown := by
  rw [← (equivSum Counter).symm.sum_comp f]
  simp only [Fintype.sum_sum_type, equivSum, Equiv.coe_fn_symm_mk,
    Finset.univ_unique, Finset.sum_singleton]
  ring

end ExtraB

/-- Residual coordinates for Route B: active label, gated decision and route-specific extras. -/
inductive CoordinateB (Counter Label : Type u) where
  | label (label : Label)
  | gate (label : Label)
  | extra (extra : ExtraB Counter)
  deriving DecidableEq, Repr

namespace CoordinateB

/-- Finite sum representation of Route-B residual coordinates. -/
def equivSum (Counter Label : Type u) :
    CoordinateB Counter Label ≃ Label ⊕ Label ⊕ ExtraB Counter where
  toFun
    | .label label => .inl label
    | .gate label => .inr (.inl label)
    | .extra extra => .inr (.inr extra)
  invFun
    | .inl label => .label label
    | .inr (.inl label) => .gate label
    | .inr (.inr extra) => .extra extra
  left_inv := by
    intro coordinate
    cases coordinate <;> rfl
  right_inv := by
    intro value
    cases value with
    | inl label => rfl
    | inr value =>
      cases value with
      | inl label => rfl
      | inr extra => rfl

instance [Fintype Counter] [Fintype Label] :
    Fintype (CoordinateB Counter Label) :=
  Fintype.ofEquiv _ (equivSum Counter Label).symm

/-- Decompose a finite sum over Route-B residual coordinates. -/
theorem sum_eq [Fintype Counter] [Fintype Label]
    (f : CoordinateB Counter Label → ℚ) :
    (∑ coordinate : CoordinateB Counter Label, f coordinate) =
      (∑ label : Label, f (.label label)) +
        (∑ label : Label, f (.gate label)) +
        (∑ extra : ExtraB Counter, f (.extra extra)) := by
  rw [← (equivSum Counter Label).symm.sum_comp f]
  simp only [Fintype.sum_sum_type, equivSum, Equiv.coe_fn_symm_mk]
  ring

end CoordinateB

abbrev DimB (Counter Label : Type u) := CoordinateB Counter Label

/-! ## Increment/decrement bookkeeping -/

namespace Operation

/-- One-hot key for the up head. -/
def incKey [DecidableEq Counter] (operation : Operation Counter) : Counter → ℚ :=
  fun counter =>
    match operation with
    | .increment selected => if selected = counter then 1 else 0
    | _ => 0

/-- One-hot key for the down head. -/
def decKey [DecidableEq Counter] (operation : Operation Counter) : Counter → ℚ :=
  fun counter =>
    match operation with
    | .decrement selected => if selected = counter then 1 else 0
    | _ => 0

/-- Number of increments of a selected counter performed by one operation. -/
def incCount (operation : Operation Counter) (counter : Counter) : Nat :=
  match operation with
  | .increment selected => if selected = counter then 1 else 0
  | _ => 0

/-- Number of decrements of a selected counter performed by one operation. -/
def decCount (operation : Operation Counter) (counter : Counter) : Nat :=
  match operation with
  | .decrement selected => if selected = counter then 1 else 0
  | _ => 0

/-- The equation a = c + b is preserved by every legal machine operation. -/
theorem counts [DecidableEq Counter]
    (operation : Operation Counter)
    {increments decrements counters : Counter → Nat}
    (invariant : ∀ counter, increments counter = counters counter + decrements counter)
    (legal : Legal operation counters)
    (counter : Counter) :
    increments counter + incCount operation counter =
      apply operation counters counter + (decrements counter + decCount operation counter) := by
  cases operation with
  | noop =>
      simpa [incCount, decCount, apply] using invariant counter
  | emit =>
      simpa [incCount, decCount, apply] using invariant counter
  | increment selected =>
      by_cases same : selected = counter
      · subst counter
        have h := invariant selected
        simp [incCount, decCount, apply, Function.update] at *
        omega
      · have h := invariant counter
        simp [incCount, decCount, apply,
          Function.update_of_ne (Ne.symm same), same] at *
        omega
  | decrement selected =>
      by_cases same : selected = counter
      · subst counter
        have positive : 0 < counters selected := legal
        have h := invariant selected
        simp [incCount, decCount, apply, Function.update] at *
        omega
      · have h := invariant counter
        simp [incCount, decCount, apply,
          Function.update_of_ne (Ne.symm same), same] at *
        omega

end Operation

/-! ## Exponential decision arithmetic -/

/-- Decision value computed from the up/down memory slots. -/
def decisionValue (increments decrements : Nat) : ℚ :=
  3 / 2 * (1 - (1 / 2 : ℚ) ^ increments) -
    (1 - (1 / 2 : ℚ) ^ decrements) - 1 / 2

/-- The Route-B decision value is bounded and has the sign of a nonzero counter. -/
theorem decisionValue_bounds (increments decrements counter : Nat)
    (invariant : increments = counter + decrements) :
    |decisionValue increments decrements| ≤ 2 ∧
      (counter = 0 → decisionValue increments decrements < 0) ∧
      (counter ≠ 0 → 0 < decisionValue increments decrements) := by
  subst invariant
  have hp : (0 : ℚ) < (1 / 2 : ℚ) ^ decrements := by positivity
  have hp1 : (1 / 2 : ℚ) ^ decrements ≤ 1 := by
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hq : (0 : ℚ) < (1 / 2 : ℚ) ^ counter := by positivity
  have hq1 : (1 / 2 : ℚ) ^ counter ≤ 1 := by
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have expanded :
      decisionValue (counter + decrements) decrements =
        (1 / 2 : ℚ) ^ decrements -
          3 / 2 * ((1 / 2 : ℚ) ^ counter * (1 / 2 : ℚ) ^ decrements) := by
    simp [decisionValue, pow_add]
    ring
  have productPositive :
      (0 : ℚ) < (1 / 2 : ℚ) ^ counter * (1 / 2 : ℚ) ^ decrements :=
    mul_pos hq hp
  have productBound :
      (1 / 2 : ℚ) ^ counter * (1 / 2 : ℚ) ^ decrements ≤
        (1 / 2 : ℚ) ^ decrements :=
    mul_le_of_le_one_left hp.le hq1
  rw [expanded]
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · intro zero
    subst counter
    simp
    linarith
  · intro nonzero
    have positiveCounter : 1 ≤ counter :=
      Nat.one_le_iff_ne_zero.mpr nonzero
    have halfPower : (1 / 2 : ℚ) ^ counter ≤ 1 / 2 := by
      calc
        (1 / 2 : ℚ) ^ counter ≤ (1 / 2 : ℚ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) positiveCounter
        _ = 1 / 2 := by norm_num
    have productHalf :
        (1 / 2 : ℚ) ^ counter * (1 / 2 : ℚ) ^ decrements ≤
          1 / 2 * (1 / 2 : ℚ) ^ decrements :=
      mul_le_mul_of_nonneg_right halfPower hp.le
    linarith

/-! ## Token embedding -/

/-- The one-hot key written by the up head. -/
def embeddingUpKey [DecidableEq Counter] (operation : Operation Counter)
    (counter : Counter) : ℚ :=
  Operation.incKey operation counter

/-- The one-hot key written by the down head. -/
def embeddingDownKey [DecidableEq Counter] (operation : Operation Counter)
    (counter : Counter) : ℚ :=
  Operation.decKey operation counter

/-- Route-B token embedding. Both heads see constant value 1 in the one coordinate. -/
def embeddingB [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (token : MachineToken Counter Label) : Vec (DimB Counter Label) :=
  fun coordinate =>
    match coordinate with
    | .label label =>
        if token.label machine.start = label then 1 else 0
    | .gate _ => 0
    | .extra extra =>
        match extra with
        | .one => 1
        | .incReg counter => embeddingUpKey (token.operation inputCounter) counter
        | .decReg counter => embeddingDownKey (token.operation inputCounter) counter
        | .readUp => 0
        | .readDown => 0

/-! ## The two delta-rule heads -/

def headUp [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter) :
    AttentionHead (DimB Counter Label) Counter Unit where
  queryWeights := fun counter coordinate =>
    match coordinate with
    | .label label => if testedCounter machine label = some counter then 1 else 0
    | _ => 0
  keyWeights := fun counter coordinate =>
    match coordinate with
    | .extra (.incReg selected) => if selected = counter then 1 else 0
    | _ => 0
  valueWeights := fun _ coordinate =>
    match coordinate with
    | .extra .one => 1
    | _ => 0
  outputWeights := fun coordinate _ =>
    match coordinate with
    | .extra .readUp => 1
    | _ => 0
  mode := .deltaRule
  decayGate := Gate.constant 1
  writeGate :=
    { weights := fun coordinate =>
        match coordinate with
        | .extra (.incReg _) => 1 / 2
        | _ => 0
      bias := 0 }

def headDown [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter) :
    AttentionHead (DimB Counter Label) Counter Unit where
  queryWeights := fun counter coordinate =>
    match coordinate with
    | .label label => if testedCounter machine label = some counter then 1 else 0
    | _ => 0
  keyWeights := fun counter coordinate =>
    match coordinate with
    | .extra (.decReg selected) => if selected = counter then 1 else 0
    | _ => 0
  valueWeights := fun _ coordinate =>
    match coordinate with
    | .extra .one => 1
    | _ => 0
  outputWeights := fun coordinate _ =>
    match coordinate with
    | .extra .readDown => 1
    | _ => 0
  mode := .deltaRule
  decayGate := Gate.constant 1
  writeGate :=
    { weights := fun coordinate =>
        match coordinate with
        | .extra (.decReg _) => 1 / 2
        | _ => 0
      bias := 0 }

/-! ## Projection laws -/

/-- The up head projects an increment token to a one-hot up key. -/
theorem headUp_key [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (token : MachineToken Counter Label) :
    matrixVectorProduct (headUp machine inputCounter).keyWeights
      (embeddingB machine inputCounter token) =
      fun counter => Operation.incKey (token.operation inputCounter) counter := by
  funext counter
  rw [CoordinateB.sum_eq]
  rw [ExtraB.sum_eq]
  simp [matrixVectorProduct, headUp, embeddingB, Operation.incKey]

/-- The down head projects a decrement token to a one-hot down key. -/
theorem headDown_key [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (token : MachineToken Counter Label) :
    matrixVectorProduct (headDown machine inputCounter).keyWeights
      (embeddingB machine inputCounter token) =
      fun counter => Operation.decKey (token.operation inputCounter) counter := by
  funext counter
  rw [CoordinateB.sum_eq]
  rw [ExtraB.sum_eq]
  simp [matrixVectorProduct, headDown, embeddingB, Operation.decKey]

/-- Both heads read the constant value one from every token embedding. -/
theorem headUp_value [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (token : MachineToken Counter Label) :
    matrixVectorProduct (headUp machine inputCounter).valueWeights
      (embeddingB machine inputCounter token) = fun _ : Unit => 1 := by
  funext unit
  rw [CoordinateB.sum_eq]
  rw [ExtraB.sum_eq]
  simp [matrixVectorProduct, headUp, embeddingB]

/-- Both heads read the constant value one from every token embedding. -/
theorem headDown_value [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (token : MachineToken Counter Label) :
    matrixVectorProduct (headDown machine inputCounter).valueWeights
      (embeddingB machine inputCounter token) = fun _ : Unit => 1 := by
  funext unit
  rw [CoordinateB.sum_eq]
  rw [ExtraB.sum_eq]
  simp [matrixVectorProduct, headDown, embeddingB]

/-- The up head writes at strength one half exactly on increment tokens. -/
theorem headUp_beta [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (token : MachineToken Counter Label) :
    (headUp machine inputCounter).writeGate.eval
      (embeddingB machine inputCounter token) =
      match token.operation inputCounter with
      | .increment _ => 1 / 2
      | _ => 0 := by
  cases operation : token.operation inputCounter <;>
    norm_num [Gate.eval, headUp, dotProduct, CoordinateB.sum_eq,
      ExtraB.sum_eq, embeddingB, Operation.incKey, operation, clamp01]

/-- The down head writes at strength one half exactly on decrement tokens. -/
theorem headDown_beta [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (token : MachineToken Counter Label) :
    (headDown machine inputCounter).writeGate.eval
      (embeddingB machine inputCounter token) =
      match token.operation inputCounter with
      | .decrement _ => 1 / 2
      | _ => 0 := by
  cases operation : token.operation inputCounter <;>
    norm_num [Gate.eval, headDown, dotProduct, CoordinateB.sum_eq,
      ExtraB.sum_eq, embeddingB, Operation.decKey, operation, clamp01]

/-- The decay gate of both Route-B heads is fixed to one. -/
theorem headUp_decay [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (token : MachineToken Counter Label) :
    (headUp machine inputCounter).decayGate.eval
      (embeddingB machine inputCounter token) = 1 := by
  simp [Gate.eval, headUp, Gate.constant, dotProduct]

/-- The decay gate of both Route-B heads is fixed to one. -/
theorem headDown_decay [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (token : MachineToken Counter Label) :
    (headDown machine inputCounter).decayGate.eval
      (embeddingB machine inputCounter token) = 1 := by
  simp [Gate.eval, headDown, Gate.constant, dotProduct]

/-! ## Exponential memory invariants -/

/-- The up head stores 1 - 2^(-a_r), where a_r counts increments of counter r. -/
theorem headUp_write [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : Memory Counter Unit) (increments : Counter → Nat)
    (memoryInvariant : ∀ counter,
      memory.state () counter = 1 - (1 / 2 : ℚ) ^ increments counter)
    (token : MachineToken Counter Label) (selected : Counter) :
    ((headUp machine inputCounter).write memory
      (embeddingB machine inputCounter token)).state () selected =
      1 - (1 / 2 : ℚ) ^
        (increments selected + Operation.incCount (token.operation inputCounter) selected) := by
  have decay := headUp_decay machine inputCounter token
  have beta := headUp_beta machine inputCounter token
  have key := headUp_key machine inputCounter token
  have value := headUp_value machine inputCounter token
  change deltaWrite
      ((headUp machine inputCounter).decayGate.eval
        (embeddingB machine inputCounter token))
      ((headUp machine inputCounter).writeGate.eval
        (embeddingB machine inputCounter token))
      memory.state
      (matrixVectorProduct (headUp machine inputCounter).keyWeights
        (embeddingB machine inputCounter token))
      (matrixVectorProduct (headUp machine inputCounter).valueWeights
        (embeddingB machine inputCounter token)) () selected = _
  rw [decay, beta, key, value]
  cases operation : token.operation inputCounter with
  | increment counter =>
      have oneHot :
          Operation.incKey (.increment counter) = oneHotKey counter := by
        funext index
        simp [Operation.incKey, oneHotKey]
      rw [oneHot]
      rw [deltaWrite_oneHot]
      by_cases same : selected = counter
      · subst selected
        simp only [Operation.incCount, if_pos rfl]
        rw [memoryInvariant, pow_succ]
        ring
      · have different : selected ≠ counter := same
        simp [Operation.incCount, different, memoryInvariant]
  | decrement counter =>
      have zeroKey :
          Operation.incKey (.decrement counter) = fun _ => 0 := by
        funext index
        simp [Operation.incKey]
      rw [zeroKey, deltaWrite_zero_strength]
      simp [Operation.incCount, memoryInvariant]
  | noop =>
      rw [deltaWrite_zero_strength]
      simp [Operation.incCount, Operation.incKey, memoryInvariant]
  | emit =>
      rw [deltaWrite_zero_strength]
      simp [Operation.incCount, Operation.incKey, memoryInvariant]

/-- The down head stores 1 - 2^(-b_r), where b_r counts decrements of counter r. -/
theorem headDown_write [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : Memory Counter Unit) (decrements : Counter → Nat)
    (memoryInvariant : ∀ counter,
      memory.state () counter = 1 - (1 / 2 : ℚ) ^ decrements counter)
    (token : MachineToken Counter Label) (selected : Counter) :
    ((headDown machine inputCounter).write memory
      (embeddingB machine inputCounter token)).state () selected =
      1 - (1 / 2 : ℚ) ^
        (decrements selected + Operation.decCount (token.operation inputCounter) selected) := by
  have decay := headDown_decay machine inputCounter token
  have beta := headDown_beta machine inputCounter token
  have key := headDown_key machine inputCounter token
  have value := headDown_value machine inputCounter token
  change deltaWrite
      ((headDown machine inputCounter).decayGate.eval
        (embeddingB machine inputCounter token))
      ((headDown machine inputCounter).writeGate.eval
        (embeddingB machine inputCounter token))
      memory.state
      (matrixVectorProduct (headDown machine inputCounter).keyWeights
        (embeddingB machine inputCounter token))
      (matrixVectorProduct (headDown machine inputCounter).valueWeights
        (embeddingB machine inputCounter token)) () selected = _
  rw [decay, beta, key, value]
  cases operation : token.operation inputCounter with
  | decrement counter =>
      have oneHot :
          Operation.decKey (.decrement counter) = oneHotKey counter := by
        funext index
        simp [Operation.decKey, oneHotKey]
      rw [oneHot]
      rw [deltaWrite_oneHot]
      by_cases same : selected = counter
      · subst selected
        simp only [Operation.decCount, if_pos rfl]
        rw [memoryInvariant, pow_succ]
        ring
      · have different : selected ≠ counter := same
        simp [Operation.decCount, different, memoryInvariant]
  | increment counter =>
      have zeroKey :
          Operation.decKey (.increment counter) = fun _ => 0 := by
        funext index
        simp [Operation.decKey]
      rw [zeroKey, deltaWrite_zero_strength]
      simp [Operation.decCount, memoryInvariant]
  | noop =>
      rw [deltaWrite_zero_strength]
      simp [Operation.decCount, Operation.decKey, memoryInvariant]
  | emit =>
      rw [deltaWrite_zero_strength]
      simp [Operation.decCount, Operation.decKey, memoryInvariant]

/-! ## Query and readout laws -/

/-- The query vector selecting the counter tested at a label. -/
def testQuery (machine : CounterMachine Counter Label) (label : Label) : Vec Counter :=
  fun counter => if testedCounter machine label = some counter then 1 else 0

/-- Both heads query the counter tested by the current token label. -/
theorem headUp_query [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (token : MachineToken Counter Label) :
    matrixVectorProduct (headUp machine inputCounter).queryWeights
      (embeddingB machine inputCounter token) =
      testQuery machine (token.label machine.start) := by
  funext counter
  rw [CoordinateB.sum_eq]
  rw [ExtraB.sum_eq]
  simp [matrixVectorProduct, headUp, embeddingB, testQuery]

/-- The down head uses the same query vector as the up head. -/
theorem headDown_query [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (token : MachineToken Counter Label) :
    matrixVectorProduct (headDown machine inputCounter).queryWeights
      (embeddingB machine inputCounter token) =
      testQuery machine (token.label machine.start) := by
  funext counter
  rw [CoordinateB.sum_eq]
  rw [ExtraB.sum_eq]
  simp [matrixVectorProduct, headDown, embeddingB, testQuery]

/-- The up head reads the tested up-memory slot, or zero when no counter is tested. -/
theorem headUp_readout [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : Memory Counter Unit) (token : MachineToken Counter Label) :
    ((headUp machine inputCounter).readout memory
      (embeddingB machine inputCounter token)) () =
      match testedCounter machine (token.label machine.start) with
      | none => 0
      | some selected => memory.state () selected := by
  change matrixVectorProduct memory.state
      (matrixVectorProduct (headUp machine inputCounter).queryWeights
        (embeddingB machine inputCounter token)) () = _
  rw [headUp_query]
  cases h : testedCounter machine (token.label machine.start) with
  | none => simp [testQuery, h, matrixVectorProduct]
  | some selected =>
      have queryEq : testQuery machine (token.label machine.start) =
          oneHotKey selected := by
        funext counter
        simp [testQuery, h, oneHotKey]
      rw [queryEq, matrixVectorProduct_oneHot]

/-- The down head reads the tested down-memory slot, or zero when no counter is tested. -/
theorem headDown_readout [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : Memory Counter Unit) (token : MachineToken Counter Label) :
    ((headDown machine inputCounter).readout memory
      (embeddingB machine inputCounter token)) () =
      match testedCounter machine (token.label machine.start) with
      | none => 0
      | some selected => memory.state () selected := by
  change matrixVectorProduct memory.state
      (matrixVectorProduct (headDown machine inputCounter).queryWeights
        (embeddingB machine inputCounter token)) () = _
  rw [headDown_query]
  cases h : testedCounter machine (token.label machine.start) with
  | none => simp [testQuery, h, matrixVectorProduct]
  | some selected =>
      have queryEq : testQuery machine (token.label machine.start) =
          oneHotKey selected := by
        funext counter
        simp [testQuery, h, oneHotKey]
      rw [queryEq, matrixVectorProduct_oneHot]

/-- Shared affine score 3/2 * up - down - 1/2. -/
def scoreMatrixB : Matrix Label (ExtraB Counter) ℚ :=
  fun _ extra =>
    match extra with
    | .readUp => 3 / 2
    | .readDown => -1
    | _ => 0

def scoreBiasB : Label → ℚ := fun _ => -1 / 2

/-- Unembedding coefficient for a successor of the current label. -/
def successorCoefficient (machine : CounterMachine Counter Label)
    (label : Label) (candidate : MachineToken Counter Label) : ℚ :=
  if zeroBranchToken machine label = some candidate ∨
      positiveBranchToken machine label = some candidate then 1 else 0

/-- Sign coefficient: positive branch gets +1, zero branch gets -1. -/
def signCoefficient (machine : CounterMachine Counter Label)
    (label : Label) (candidate : MachineToken Counter Label) : ℚ :=
  (if positiveBranchToken machine label = some candidate then 1 else 0) -
    (if zeroBranchToken machine label = some candidate then 1 else 0)

/-! ## Route-B scoring function -/

/-- Decision value associated with the current instruction label. -/
def decisionValueForLabel (machine : CounterMachine Counter Label)
    (label : Label) (increments decrements : Counter → Nat) : ℚ :=
  match testedCounter machine label with
  | none => -1 / 2
  | some selected => decisionValue (increments selected) (decrements selected)

/-- Exact abstract score implemented by Route-B unembedding. -/
def scoreB (machine : CounterMachine Counter Label)
    (label : Label) (increments decrements : Counter → Nat)
    (candidate : MachineToken Counter Label) : ℚ :=
  successorCoefficient machine label candidate +
    decisionValueForLabel machine label increments decrements *
      signCoefficient machine label candidate

/-! ## Strict Route-B next-token decision -/

/-- The Route-B score has the machine's next token as its strict winner. -/
theorem scoreB_strictWinner [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label)
    (label : Label) (counters increments decrements : Counter → Nat)
    (invariant : ∀ counter,
      increments counter = counters counter + decrements counter)
    {winner : MachineToken Counter Label}
    (next : nextToken machine
      { label := label, counters := counters, output := 0 } = some winner) :
    StrictWinner (scoreB machine label increments decrements) winner := by
  intro candidate different
  cases instruction : machine.instruction label with
  | increment counter nextLabel =>
      have winnerEq : winner = .step nextLabel (.increment counter) := by
        have h : some (.step nextLabel (.increment counter)) = some winner := by
          simpa [nextToken, instruction] using next
        injection h with equality
        exact equality.symm
      subst winner
      by_cases same : candidate = .step nextLabel (.increment counter)
      · exact (different same)
      · have candidateScore :
            scoreB machine label increments decrements candidate = 0 := by
          simp [scoreB, decisionValueForLabel, successorCoefficient,
            signCoefficient, zeroBranchToken, positiveBranchToken,
            instruction, same]
        have winnerScore :
            scoreB machine label increments decrements
              (.step nextLabel (.increment counter)) = 1 := by
          simp [scoreB, decisionValueForLabel, successorCoefficient,
            signCoefficient, zeroBranchToken, positiveBranchToken,
            instruction]
        rw [candidateScore, winnerScore]
        norm_num
  | emit nextLabel =>
      have winnerEq : winner = .step nextLabel .emit := by
        have h : some (.step nextLabel .emit) = some winner := by
          simpa [nextToken, instruction] using next
        injection h with equality
        exact equality.symm
      subst winner
      by_cases same : candidate = .step nextLabel .emit
      · exact (different same)
      · have candidateScore :
            scoreB machine label increments decrements candidate = 0 := by
          simp [scoreB, decisionValueForLabel, successorCoefficient,
            signCoefficient, zeroBranchToken, positiveBranchToken,
            instruction, same]
        have winnerScore :
            scoreB machine label increments decrements
              (.step nextLabel .emit) = 1 := by
          simp [scoreB, decisionValueForLabel, successorCoefficient,
            signCoefficient, zeroBranchToken, positiveBranchToken,
            instruction]
        rw [candidateScore, winnerScore]
        norm_num
  | zeroOrDecrement counter zeroBranch positiveBranch =>
      by_cases zero : counters counter = 0
      · have winnerEq : winner = .step zeroBranch .noop := by
          have h : some (.step zeroBranch .noop) = some winner := by
            simpa [nextToken, instruction, zero] using next
          injection h with equality
          exact equality.symm
        subst winner
        have decision := decisionValue_bounds
          (increments counter) (decrements counter) (counters counter)
          (invariant counter)
        have negative : decisionValue (increments counter) (decrements counter) < 0 :=
          decision.2.1 zero
        by_cases isPositive : candidate =
            .step positiveBranch (.decrement counter)
        · have candidateScore :
              scoreB machine label increments decrements candidate =
                1 + decisionValue (increments counter) (decrements counter) := by
            subst candidate
            simp [scoreB, decisionValueForLabel, successorCoefficient,
              signCoefficient, testedCounter, zeroBranchToken,
              positiveBranchToken, instruction]
          have winnerScore :
              scoreB machine label increments decrements
                (.step zeroBranch .noop) =
                  1 - decisionValue (increments counter) (decrements counter) := by
            simp [scoreB, decisionValueForLabel, successorCoefficient,
              signCoefficient, testedCounter, zeroBranchToken,
              positiveBranchToken, instruction]
          rw [candidateScore, winnerScore]
          linarith
        · have candidateScore :
              scoreB machine label increments decrements candidate = 0 := by
            simp [scoreB, decisionValueForLabel, successorCoefficient,
              signCoefficient, testedCounter, zeroBranchToken,
              positiveBranchToken, instruction, isPositive, different]
          have winnerScore :
              scoreB machine label increments decrements
                (.step zeroBranch .noop) =
                  1 - decisionValue (increments counter) (decrements counter) := by
            simp [scoreB, decisionValueForLabel, successorCoefficient,
              signCoefficient, testedCounter, zeroBranchToken,
              positiveBranchToken, instruction]
          rw [candidateScore, winnerScore]
          linarith
      · have winnerEq : winner = .step positiveBranch (.decrement counter) := by
          have h : some (.step positiveBranch (.decrement counter)) = some winner := by
            simpa [nextToken, instruction, zero] using next
          injection h with equality
          exact equality.symm
        subst winner
        have decision := decisionValue_bounds
          (increments counter) (decrements counter) (counters counter)
          (invariant counter)
        have positiveCounter : counters counter ≠ 0 := zero
        have positive : 0 < decisionValue (increments counter) (decrements counter) :=
          decision.2.2 positiveCounter
        by_cases isZero : candidate = .step zeroBranch .noop
        · have candidateScore :
              scoreB machine label increments decrements candidate =
                1 - decisionValue (increments counter) (decrements counter) := by
            subst candidate
            simp [scoreB, decisionValueForLabel, successorCoefficient,
              signCoefficient, testedCounter, zeroBranchToken,
              positiveBranchToken, instruction]
          have winnerScore :
              scoreB machine label increments decrements
                (.step positiveBranch (.decrement counter)) =
                  1 + decisionValue (increments counter) (decrements counter) := by
            simp [scoreB, decisionValueForLabel, successorCoefficient,
              signCoefficient, testedCounter, zeroBranchToken,
              positiveBranchToken, instruction]
          rw [candidateScore, winnerScore]
          linarith
        · have candidateScore :
              scoreB machine label increments decrements candidate = 0 := by
            simp [scoreB, decisionValueForLabel, successorCoefficient,
              signCoefficient, testedCounter, zeroBranchToken,
              positiveBranchToken, instruction, isZero, different]
          have winnerScore :
              scoreB machine label increments decrements
                (.step positiveBranch (.decrement counter)) =
                  1 + decisionValue (increments counter) (decrements counter) := by
            simp [scoreB, decisionValueForLabel, successorCoefficient,
              signCoefficient, testedCounter, zeroBranchToken,
              positiveBranchToken, instruction]
          rw [candidateScore, winnerScore]
          linarith
  | halt =>
      simp [nextToken, instruction] at next

/-- Route-B residual-stream FFN. -/
def feedForwardB [DecidableEq Label] :
    FeedForward (DimB Counter Label) (Label ⊕ Label) where
  firstWeights := fun hidden coordinate =>
    match hidden, coordinate with
    | .inl label, .label selected => if selected = label then 2 else 0
    | .inl label, .extra extra => scoreMatrixB label extra
    | .inr label, .label selected => if selected = label then 2 else 0
    | .inr label, .extra extra => -scoreMatrixB label extra
    | _, _ => 0
  firstBias := fun hidden =>
    match hidden with
    | .inl _ => -5 / 2
    | .inr _ => -3 / 2
  secondWeights := fun coordinate hidden =>
    match coordinate, hidden with
    | .gate label, .inl selected => if selected = label then 1 else 0
    | .gate label, .inr selected => if selected = label then -1 else 0
    | _, _ => 0
  secondBias := fun _ => 0


/-! ## Shared sign-gating FFN -/

/-- The scalar decision function for one candidate label. -/
def dvalB (label : Label) (input : Vec (DimB Counter Label)) : ℚ :=
  3 / 2 * input (.extra .readUp) - input (.extra .readDown) - 1 / 2

/-- ReLU of x minus ReLU of -x preserves the exact sign and magnitude. -/
theorem relu_sub_relu_neg (value : ℚ) :
    relu value - relu (-value) = value := by
  by_cases nonnegative : 0 ≤ value
  · have nonpositive : -value ≤ 0 := by linarith
    simp [relu, max_eq_left nonnegative, max_eq_right nonpositive]
  · have negative : value ≤ 0 := le_of_not_ge nonnegative
    have positive : 0 ≤ -value := by linarith
    simp [relu, max_eq_right negative, max_eq_left positive]

/-- The positive ReLU channel for label ℓ equals relu(dℓ - 2(1 - Iℓ)). -/
theorem feedForwardB_hidden_inl [Fintype Counter] [Fintype Label]
    (input : Vec (DimB Counter Label)) (label : Label) :
    (feedForwardB (Counter := Counter) (Label := Label)).hidden input (.inl label) =
      relu (dvalB label input - 2 * (1 - input (.label label))) := by
  simp only [FeedForward.hidden, feedForwardB, matrixVectorProduct,
    CoordinateB.sum_eq, dvalB]
  congr 1
  simp [ExtraB.sum_eq, scoreMatrixB]
  ring

/-- The negative ReLU channel for label ℓ equals relu(-dℓ - 2(1 - Iℓ)). -/
theorem feedForwardB_hidden_inr [Fintype Counter] [Fintype Label]
    (input : Vec (DimB Counter Label)) (label : Label) :
    (feedForwardB (Counter := Counter) (Label := Label)).hidden input (.inr label) =
      relu (-dvalB label input - 2 * (1 - input (.label label))) := by
  simp only [FeedForward.hidden, feedForwardB, matrixVectorProduct,
    CoordinateB.sum_eq, dvalB]
  congr 1
  simp [ExtraB.sum_eq, scoreMatrixB, Finset.sum_neg_distrib]
  ring

/-- The shared FFN creates a gated signed decision at the active label only. -/
theorem feedForwardB_apply_shape [Fintype Counter] [Fintype Label]
    (input : Vec (DimB Counter Label)) (active : Label)
    (labelOneHot : ∀ label,
      input (.label label) = if label = active then 1 else 0)
    (bounded : ∀ label, |dvalB label input| ≤ 2) :
    (feedForwardB (Counter := Counter) (Label := Label)).apply input =
      fun coordinate =>
        match coordinate with
        | .gate label => if label = active then dvalB label input else 0
        | _ => 0 := by
  funext coordinate
  cases coordinate with
  | label label =>
      simp [FeedForward.apply, feedForwardB, matrixVectorProduct,
        CoordinateB.sum_eq, ExtraB.sum_eq]
  | extra extra =>
      simp [FeedForward.apply, feedForwardB, matrixVectorProduct,
        CoordinateB.sum_eq, ExtraB.sum_eq]
  | gate label =>
      rw [FeedForward.apply]
      have positive := feedForwardB_hidden_inl input label
      have negative := feedForwardB_hidden_inr input label
      rw [positive, negative]
      have hiddenSum :
          matrixVectorProduct
            (feedForwardB (Counter := Counter) (Label := Label)).secondWeights
            ((feedForwardB (Counter := Counter) (Label := Label)).hidden input) (.gate label) =
          relu (dvalB label input - 2 * (1 - input (.label label))) -
            relu (-dvalB label input - 2 * (1 - input (.label label))) := by
        simp [feedForwardB, matrixVectorProduct, Fintype.sum_sum_type]
      rw [hiddenSum]
      by_cases activeLabel : label = active
      · subst label
        simp [labelOneHot active]
        exact relu_sub_relu_neg (dvalB active input)
      · have inactive : input (.label label) = 0 := by
          simp [labelOneHot, activeLabel]
        rw [inactive]
        have lower := (abs_le.mp (bounded label)).1
        have upper := (abs_le.mp (bounded label)).2
        have positiveArgument :
            dvalB label input - 2 ≤ 0 := by linarith
        have negativeArgument :
            -dvalB label input - 2 ≤ 0 := by linarith
        simp [relu_of_nonpos positiveArgument, relu_of_nonpos negativeArgument]

/-- Route-B unembedding combines successor labels with the gated signed decision. -/
def unembeddingB (machine : CounterMachine Counter Label) :
    Matrix (MachineToken Counter Label) (DimB Counter Label) :=
  fun candidate coordinate =>
    match coordinate with
    | .label label => successorCoefficient machine label candidate
    | .gate label => signCoefficient machine label candidate
    | .extra _ => 0

/-! ## Combined two-head layer -/

/-- The Route-B layer contains the up head at true and the down head at false. -/
def layerB [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter) :
    Layer (DimB Counter Label) Bool Counter Unit (Label ⊕ Label) where
  heads := fun selected =>
    if selected then headUp machine inputCounter else headDown machine inputCounter
  feedForward := feedForwardB

/-- Single-layer Route-B transformer with exactly two delta-rule heads. -/
def compileB [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter) :
    Transformer (MachineToken Counter Label)
      (DimB Counter Label) Bool Counter Unit (Label ⊕ Label) where
  embedding := embeddingB machine inputCounter
  layer := layerB machine inputCounter
  unembedding := unembeddingB machine

/-- Apply the current token write independently to the two head memories. -/
def updatedMemoryB [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Bool Counter Unit)
    (token : MachineToken Counter Label) : LayerMemory Bool Counter Unit :=
  fun selected =>
    if selected then
      (headUp machine inputCounter).write (memory selected)
        (embeddingB machine inputCounter token)
    else
      (headDown machine inputCounter).write (memory selected)
        (embeddingB machine inputCounter token)

/-- Residual vector immediately after the two attention heads have read. -/
def afterAttentionB [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Bool Counter Unit)
    (token : MachineToken Counter Label) : Vec (DimB Counter Label) :=
  let input := embeddingB machine inputCounter token
  let updated := updatedMemoryB machine inputCounter memory token
  let upRead := ((headUp machine inputCounter).readout (updated true) input) ()
  let downRead := ((headDown machine inputCounter).readout (updated false) input) ()
  fun coordinate =>
    input coordinate +
      match coordinate with
      | .extra .readUp => upRead
      | .extra .readDown => downRead
      | _ => 0

/-- Final Route-B residual after the sign-gating FFN. -/
def residualB [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Bool Counter Unit)
    (token : MachineToken Counter Label) : Vec (DimB Counter Label) :=
  let attended := afterAttentionB machine inputCounter memory token
  fun coordinate =>
    attended coordinate +
      (feedForwardB (Counter := Counter) (Label := Label)).apply attended coordinate

/-- The actual two-head Layer.forward agrees with the explicit Route-B residual model. -/
theorem layerB_forward_eq [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Bool Counter Unit)
    (token : MachineToken Counter Label) :
    (layerB machine inputCounter).forward memory
      (embeddingB machine inputCounter token) =
      (updatedMemoryB machine inputCounter memory token,
        residualB machine inputCounter memory token) := by
  simp [Layer.forward, layerB, updatedMemoryB, residualB, afterAttentionB,
    AttentionHead.projectedRead, AttentionHead.readout, AttentionHead.query,
    AttentionHead.key, AttentionHead.value, deltaRead, matrixVectorProduct,
    Fintype.sum_bool, Finset.univ_unique,
    Finset.sum_singleton, headUp, headDown]

/-! ## Joint RAM invariant -/

/-- The two delta memories encode increment and decrement counts while
their difference remains the abstract natural counter store. -/
def MemoryInvariantB
    (memory : LayerMemory Bool Counter Unit)
    (increments decrements counters : Counter → Nat) : Prop :=
  (∀ counter, increments counter = counters counter + decrements counter) ∧
  (∀ counter,
    (memory true).state () counter = 1 - (1 / 2 : ℚ) ^ increments counter) ∧
  (∀ counter,
    (memory false).state () counter = 1 - (1 / 2 : ℚ) ^ decrements counter)

/-- One legal operation preserves the joint up/down exponential memory invariant. -/
theorem updatedMemoryB_preserves [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Bool Counter Unit)
    (increments decrements counters : Counter → Nat)
    (invariant : MemoryInvariantB memory increments decrements counters)
    (token : MachineToken Counter Label)
    (legal : Operation.Legal (token.operation inputCounter)) :
    MemoryInvariantB
      (updatedMemoryB machine inputCounter memory token)
      (fun counter =>
        increments counter + Operation.incCount (token.operation inputCounter) counter)
      (fun counter =>
        decrements counter + Operation.decCount (token.operation inputCounter) counter)
      (Operation.apply (token.operation inputCounter) counters) := by
  refine ⟨?_, ?_, ?_⟩
  · intro counter
    exact Operation.counts (token.operation inputCounter)
      invariant.1 legal counter
  · intro counter
    exact headUp_write machine inputCounter (memory true) increments
      invariant.2.1 token counter
  · intro counter
    exact headDown_write machine inputCounter (memory false) decrements
      invariant.2.2 token counter

/-- After a legal Route-B write, the tested up slot encodes the updated increment count. -/
theorem updatedUpRead [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Bool Counter Unit)
    (increments decrements counters : Counter → Nat)
    (invariant : MemoryInvariantB memory increments decrements counters)
    (token : MachineToken Counter Label)
    (legal : Operation.Legal (token.operation inputCounter))
    (selected : Counter) :
    (updatedMemoryB machine inputCounter memory token true).state () selected =
      1 - (1 / 2 : ℚ) ^
        (increments selected + Operation.incCount (token.operation inputCounter) selected) := by
  exact headUp_write machine inputCounter (memory true) increments
    invariant.2.1 token selected

/-- After a legal Route-B write, the tested down slot encodes the updated decrement count. -/
theorem updatedDownRead [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Bool Counter Unit)
    (increments decrements counters : Counter → Nat)
    (invariant : MemoryInvariantB memory increments decrements counters)
    (token : MachineToken Counter Label)
    (legal : Operation.Legal (token.operation inputCounter))
    (selected : Counter) :
    (updatedMemoryB machine inputCounter memory token false).state () selected =
      1 - (1 / 2 : ℚ) ^
        (decrements selected + Operation.decCount (token.operation inputCounter) selected) := by
  exact headDown_write machine inputCounter (memory false) decrements
    invariant.2.2 token selected


/-! ## Readouts after the current token has been written -/

/-- The up readout in the attention residual is the updated up-memory slot. -/
theorem afterAttentionB_readUp [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Bool Counter Unit)
    (token : MachineToken Counter Label) :
    afterAttentionB machine inputCounter memory token (.extra .readUp) =
      match testedCounter machine (token.label machine.start) with
      | none => 0
      | some selected =>
          ((headUp machine inputCounter).write (memory true)
            (embeddingB machine inputCounter token)).state () selected := by
  simp [afterAttentionB, updatedMemoryB, headUp_readout]

/-- The down readout in the attention residual is the updated down-memory slot. -/
theorem afterAttentionB_readDown [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Bool Counter Unit)
    (token : MachineToken Counter Label) :
    afterAttentionB machine inputCounter memory token (.extra .readDown) =
      match testedCounter machine (token.label machine.start) with
      | none => 0
      | some selected =>
          ((headDown machine inputCounter).write (memory false)
            (embeddingB machine inputCounter token)).state () selected := by
  simp [afterAttentionB, updatedMemoryB, headDown_readout]

/-- The scalar decision in the residual is computed from updated up/down slots. -/
theorem dvalB_afterAttention [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Bool Counter Unit)
    (increments decrements counters : Counter → Nat)
    (invariant : MemoryInvariantB memory increments decrements counters)
    (token : MachineToken Counter Label)
    (legal : Operation.Legal (token.operation inputCounter)) :
    dvalB (token.label machine.start)
      (afterAttentionB machine inputCounter memory token) =
      decisionValueForLabel machine (token.label machine.start)
        (fun selected =>
          increments selected + Operation.incCount (token.operation inputCounter) selected)
        (fun selected =>
          decrements selected + Operation.decCount (token.operation inputCounter) selected) := by
  rw [dvalB, afterAttentionB_readUp, afterAttentionB_readDown]
  cases tested : testedCounter machine (token.label machine.start) with
  | none => norm_num [decisionValueForLabel, tested]
  | some selected =>
      rw [headUp_write machine inputCounter (memory true) increments
        invariant.2.1 token selected]
      rw [headDown_write machine inputCounter (memory false) decrements
        invariant.2.2 token selected]
      simp [decisionValueForLabel, tested, decisionValue]

/-! ## Label and decision bounds in the concrete attention residual -/

/-! ## Canonical residual representation from the current memories -/

/-- Up-memory read for the counter tested at the latest token label. -/
def readUpMemoryB (machine : CounterMachine Counter Label)
    (memory : LayerMemory Bool Counter Unit)
    (token : MachineToken Counter Label) : ℚ :=
  match testedCounter machine (token.label machine.start) with
  | none => 0
  | some selected => (memory true).state () selected

/-- Down-memory read for the counter tested at the latest token label. -/
def readDownMemoryB (machine : CounterMachine Counter Label)
    (memory : LayerMemory Bool Counter Unit)
    (token : MachineToken Counter Label) : ℚ :=
  match testedCounter machine (token.label machine.start) with
  | none => 0
  | some selected => (memory false).state () selected

/-- Decision value computed directly from the two recurrent memories. -/
def decisionFromMemoryB (machine : CounterMachine Counter Label)
    (memory : LayerMemory Bool Counter Unit)
    (token : MachineToken Counter Label) : ℚ :=
  3 / 2 * readUpMemoryB machine memory token -
    readDownMemoryB machine memory token - 1 / 2

/-- The two stored exponential slots decode to the algebraic decisionValue. -/
theorem decisionFromMemoryB_eq [Fintype Counter] [Fintype Label]
    (machine : CounterMachine Counter Label)
    (memory : LayerMemory Bool Counter Unit)
    (increments decrements counters : Counter → Nat)
    (invariant : MemoryInvariantB memory increments decrements counters)
    (token : MachineToken Counter Label) :
    decisionFromMemoryB machine memory token =
      decisionValueForLabel machine (token.label machine.start) increments decrements := by
  unfold decisionFromMemoryB
  cases tested : testedCounter machine (token.label machine.start) with
  | none => simp [readUpMemoryB, readDownMemoryB, decisionValueForLabel, tested]
  | some selected =>
      simp [readUpMemoryB, readDownMemoryB, decisionValueForLabel, tested,
        invariant.2.1 selected, invariant.2.2 selected, decisionValue]
      ring

/-- Canonical Route-B residual recovered from the current two-head memories and last token. -/
def residualFromMemoryB [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Bool Counter Unit)
    (token : MachineToken Counter Label) : Vec (DimB Counter Label) :=
  fun coordinate =>
    match coordinate with
    | .label label =>
        if token.label machine.start = label then 1 else 0
    | .gate label =>
        if label = token.label machine.start then
          decisionFromMemoryB machine memory token
        else 0
    | .extra extra =>
        match extra with
        | .one => 1
        | .incReg counter =>
            Operation.incKey (token.operation inputCounter) counter
        | .decReg counter =>
            Operation.decKey (token.operation inputCounter) counter
        | .readUp => readUpMemoryB machine memory token
        | .readDown => readDownMemoryB machine memory token

/-- Every label coordinate in the attention residual is the token's one-hot label. -/
theorem afterAttentionB_labelOneHot [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Bool Counter Unit) (token : MachineToken Counter Label) :
    ∀ label,
      afterAttentionB machine inputCounter memory token (.label label) =
        if label = token.label machine.start then 1 else 0 := by
  intro label
  rw [afterAttentionB_label]
  by_cases same : token.label machine.start = label
  · simp [same]
  · simp [same]

/-- The attention residual retains the current token's one-hot label. -/
theorem afterAttentionB_label [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Bool Counter Unit) (token : MachineToken Counter Label)
    (label : Label) :
    afterAttentionB machine inputCounter memory token (.label label) =
      if token.label machine.start = label then 1 else 0 := by
  simp [afterAttentionB, embeddingB]

/-- Every candidate label sees the same scalar readout decision. -/
theorem afterAttentionB_decision [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Bool Counter Unit) (token : MachineToken Counter Label)
    (label : Label) :
    dvalB label (afterAttentionB machine inputCounter memory token) =
      dvalB (token.label machine.start)
        (afterAttentionB machine inputCounter memory token) := by
  simp [dvalB]

/-- The concrete Route-B readout decision remains in [-2, 2]. -/
theorem afterAttentionB_decision_bound [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Bool Counter Unit)
    (increments decrements counters : Counter → Nat)
    (invariant : MemoryInvariantB memory increments decrements counters)
    (token : MachineToken Counter Label)
    (legal : Operation.Legal (token.operation inputCounter))
    (label : Label) :
    |dvalB label (afterAttentionB machine inputCounter memory token)| ≤ 2 := by
  rw [afterAttentionB_decision]
  rw [dvalB_afterAttention machine inputCounter memory increments decrements
    counters invariant token legal]
  cases tested : testedCounter machine (token.label machine.start) with
  | none =>
      simp [decisionValueForLabel, tested]
      norm_num
  | some selected =>
      simp only [decisionValueForLabel, tested]
      have countsInvariant := Operation.counts
        (token.operation inputCounter) invariant.1 legal selected
      exact (decisionValue_bounds
        (increments selected + Operation.incCount (token.operation inputCounter) selected)
        (decrements selected + Operation.decCount (token.operation inputCounter) selected)
        (Operation.apply (token.operation inputCounter) counters selected)
        countsInvariant).1

/-! ## Residual representation after the Route-B FFN -/

/-- The Route-B FFN leaves label coordinates unchanged. -/
theorem residualB_label [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Bool Counter Unit)
    (increments decrements counters : Counter → Nat)
    (invariant : MemoryInvariantB memory increments decrements counters)
    (token : MachineToken Counter Label)
    (legal : Operation.Legal (token.operation inputCounter))
    (label : Label) :
    residualB machine inputCounter memory token (.label label) =
      if token.label machine.start = label then 1 else 0 := by
  unfold residualB
  have labelOneHot := afterAttentionB_labelOneHot machine inputCounter memory token
  have bounded := fun candidate =>
    afterAttentionB_decision_bound machine inputCounter memory increments
      decrements counters invariant token legal candidate
  rw [feedForwardB_apply_shape
    (afterAttentionB machine inputCounter memory token)
    (token.label machine.start) labelOneHot bounded]
  simp [afterAttentionB_label]

/-- The gate coordinate is the signed decision at the active machine label only. -/
theorem residualB_gate [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Bool Counter Unit)
    (increments decrements counters : Counter → Nat)
    (invariant : MemoryInvariantB memory increments decrements counters)
    (token : MachineToken Counter Label)
    (legal : Operation.Legal (token.operation inputCounter))
    (label : Label) :
    residualB machine inputCounter memory token (.gate label) =
      if label = token.label machine.start then
        decisionValueForLabel machine (token.label machine.start)
          (fun selected =>
            increments selected + Operation.incCount (token.operation inputCounter) selected)
          (fun selected =>
            decrements selected + Operation.decCount (token.operation inputCounter) selected)
      else 0 := by
  unfold residualB
  have labelOneHot := afterAttentionB_labelOneHot machine inputCounter memory token
  have bounded := fun candidate =>
    afterAttentionB_decision_bound machine inputCounter memory increments
      decrements counters invariant token legal candidate
  rw [feedForwardB_apply_shape
    (afterAttentionB machine inputCounter memory token)
    (token.label machine.start) labelOneHot bounded]
  simp [afterAttentionB, embeddingB, dvalB_afterAttention]

/-- FFN output is zero on every extra memory/readout coordinate. -/
theorem residualB_extra [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Bool Counter Unit)
    (increments decrements counters : Counter → Nat)
    (invariant : MemoryInvariantB memory increments decrements counters)
    (token : MachineToken Counter Label)
    (legal : Operation.Legal (token.operation inputCounter))
    (extra : ExtraB Counter) :
    residualB machine inputCounter memory token (.extra extra) =
      afterAttentionB machine inputCounter memory token (.extra extra) := by
  unfold residualB
  have labelOneHot := afterAttentionB_labelOneHot machine inputCounter memory token
  have bounded := fun candidate =>
    afterAttentionB_decision_bound machine inputCounter memory increments
      decrements counters invariant token legal candidate
  rw [feedForwardB_apply_shape
    (afterAttentionB machine inputCounter memory token)
    (token.label machine.start) labelOneHot bounded]
  rfl

/-! ## Recurrent-state representation law -/

/-- The residual returned by the real Route-B layer is exactly the canonical
residual decoded from the two updated recurrent memories and the current token. -/
theorem residualB_eq_residualFromMemoryB [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Bool Counter Unit)
    (increments decrements counters : Counter → Nat)
    (invariant : MemoryInvariantB memory increments decrements counters)
    (token : MachineToken Counter Label)
    (legal : Operation.Legal (token.operation inputCounter)) :
    residualB machine inputCounter memory token =
      residualFromMemoryB machine inputCounter
        (updatedMemoryB machine inputCounter memory token) token := by
  have invariantNext := updatedMemoryB_preserves machine inputCounter memory
    increments decrements counters invariant token legal
  have decisionEq := decisionFromMemoryB_eq machine
    (updatedMemoryB machine inputCounter memory token)
    (fun selected =>
      increments selected + Operation.incCount (token.operation inputCounter) selected)
    (fun selected =>
      decrements selected + Operation.decCount (token.operation inputCounter) selected)
    (Operation.apply (token.operation inputCounter) counters)
    invariantNext token
  funext coordinate
  cases coordinate with
  | label label =>
      simp [residualB_label, residualFromMemoryB, invariant, legal]
  | gate label =>
      rw [residualB_gate machine inputCounter memory increments decrements
        counters invariant token legal label]
      simp [residualFromMemoryB, decisionEq]
  | extra extra =>
      cases extra with
      | one =>
          rw [residualB_extra machine inputCounter memory increments decrements
            counters invariant token legal .one]
          simp [afterAttentionB, residualFromMemoryB, embeddingB,
            updatedMemoryB]
      | incReg selected =>
          rw [residualB_extra machine inputCounter memory increments decrements
            counters invariant token legal (.incReg selected)]
          simp [afterAttentionB, residualFromMemoryB, embeddingB,
            updatedMemoryB]
      | decReg selected =>
          rw [residualB_extra machine inputCounter memory increments decrements
            counters invariant token legal (.decReg selected)]
          simp [afterAttentionB, residualFromMemoryB, embeddingB,
            updatedMemoryB]
      | readUp =>
          rw [residualB_extra machine inputCounter memory increments decrements
            counters invariant token legal .readUp]
          rw [afterAttentionB_readUp]
          simp [residualFromMemoryB, readUpMemoryB, updatedMemoryB]
      | readDown =>
          rw [residualB_extra machine inputCounter memory increments decrements
            counters invariant token legal .readDown]
          rw [afterAttentionB_readDown]
          simp [residualFromMemoryB, readDownMemoryB, updatedMemoryB]

/-! ## Unembedding and concrete transformer logits -/

/-- The Route-B unembedding of the actual post-FFN residual equals the abstract score. -/
theorem residualB_unembedding_score [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Bool Counter Unit)
    (increments decrements counters : Counter → Nat)
    (invariant : MemoryInvariantB memory increments decrements counters)
    (token : MachineToken Counter Label)
    (legal : Operation.Legal (token.operation inputCounter))
    (candidate : MachineToken Counter Label) :
    matrixVectorProduct (unembeddingB machine)
      (residualB machine inputCounter memory token) candidate =
      scoreB machine (token.label machine.start)
        (fun selected =>
          increments selected + Operation.incCount (token.operation inputCounter) selected)
        (fun selected =>
          decrements selected + Operation.decCount (token.operation inputCounter) selected)
        candidate := by
  rw [CoordinateB.sum_eq]
  simp [matrixVectorProduct, unembeddingB, residualB_label, residualB_gate,
    residualB_extra, successorCoefficient, signCoefficient,
    scoreB, decisionValueForLabel]
  ring

/-- The compiled Route-B transformer logits after a token feed are exactly the Route-B score. -/
theorem compileB_logits_after_step [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Bool Counter Unit) (previous : Vec (DimB Counter Label))
    (increments decrements counters : Counter → Nat)
    (invariant : MemoryInvariantB memory increments decrements counters)
    (token : MachineToken Counter Label)
    (legal : Operation.Legal (token.operation inputCounter))
    (candidate : MachineToken Counter Label) :
    (compileB machine inputCounter).logits
      ((compileB machine inputCounter).feed (memory, previous) token) candidate =
      scoreB machine (token.label machine.start)
        (fun selected =>
          increments selected + Operation.incCount (token.operation inputCounter) selected)
        (fun selected =>
          decrements selected + Operation.decCount (token.operation inputCounter) selected)
        candidate := by
  change matrixVectorProduct (unembeddingB machine)
    (((layerB machine inputCounter).forward memory
      (embeddingB machine inputCounter token)).2) candidate = _
  rw [layerB_forward_eq]
  exact residualB_unembedding_score machine inputCounter memory
    increments decrements counters invariant token legal candidate

/-- The compiled Route-B transformer has the machine's next token as its strict greedy winner. -/
theorem compileB_logits_strictWinner [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Bool Counter Unit) (previous : Vec (DimB Counter Label))
    (increments decrements counters : Counter → Nat)
    (invariant : MemoryInvariantB memory increments decrements counters)
    (token : MachineToken Counter Label)
    (legal : Operation.Legal (token.operation inputCounter))
    {winner : MachineToken Counter Label}
    (next : nextToken machine
      { label := token.label machine.start
        counters := Operation.apply (token.operation inputCounter) counters
        output := 0 } = some winner) :
    StrictWinner
      ((compileB machine inputCounter).logits
        ((compileB machine inputCounter).feed (memory, previous) token))
      winner := by
  intro candidate different
  rw [compileB_logits_after_step machine inputCounter memory previous
    increments decrements counters invariant token legal candidate]
  have nextUpdated :
      nextToken machine
        { label := token.label machine.start
          counters := Operation.apply (token.operation inputCounter) counters
          output := 0 } = some winner := next
  exact
    (scoreB_strictWinner machine (token.label machine.start)
      (Operation.apply (token.operation inputCounter) counters)
      (fun selected =>
        increments selected + Operation.incCount (token.operation inputCounter) selected)
      (fun selected =>
        decrements selected + Operation.decCount (token.operation inputCounter) selected)
      (by
        intro selected
        exact Operation.counts (token.operation inputCounter) invariant.1 legal selected)
      nextUpdated) candidate different

/-! ## Current-state logit and feed correspondence -/

/-- The canonical Route-B residual's unembedding is exactly the score
computed from the counters represented by the two memories. -/
theorem residualFromMemoryB_unembedding_score [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Bool Counter Unit)
    (increments decrements counters : Counter → Nat)
    (invariant : MemoryInvariantB memory increments decrements counters)
    (token : MachineToken Counter Label)
    (candidate : MachineToken Counter Label) :
    matrixVectorProduct (unembeddingB machine)
      (residualFromMemoryB machine inputCounter memory token) candidate =
      scoreB machine (token.label machine.start) increments decrements candidate := by
  rw [CoordinateB.sum_eq]
  simp [matrixVectorProduct, unembeddingB, residualFromMemoryB,
    successorCoefficient, signCoefficient, scoreB]
  rw [decisionFromMemoryB_eq machine memory increments decrements
    counters invariant token]
  ring

/-- The current Route-B transformer logits are the score of its current recurrent memory. -/
theorem compileB_current_logits [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Bool Counter Unit)
    (increments decrements counters : Counter → Nat)
    (invariant : MemoryInvariantB memory increments decrements counters)
    (token : MachineToken Counter Label) :
    (compileB machine inputCounter).logits
      (memory, residualFromMemoryB machine inputCounter memory token) =
      scoreB machine (token.label machine.start) increments decrements := by
  funext candidate
  change matrixVectorProduct (unembeddingB machine)
    (residualFromMemoryB machine inputCounter memory token) candidate = _
  exact residualFromMemoryB_unembedding_score machine inputCounter memory
    increments decrements counters invariant token candidate

/-- Feeding one legal token is exactly a memory update plus its canonical Route-B residual. -/
theorem compileB_feed_represents [Fintype Counter] [Fintype Label]
    [DecidableEq Counter] [DecidableEq Label]
    (machine : CounterMachine Counter Label) (inputCounter : Counter)
    (memory : LayerMemory Bool Counter Unit) (previous : Vec (DimB Counter Label))
    (increments decrements counters : Counter → Nat)
    (invariant : MemoryInvariantB memory increments decrements counters)
    (token : MachineToken Counter Label)
    (legal : Operation.Legal (token.operation inputCounter) counters) :
    (compileB machine inputCounter).feed (memory, previous) token =
      (updatedMemoryB machine inputCounter memory token,
        residualFromMemoryB machine inputCounter
          (updatedMemoryB machine inputCounter memory token) token) := by
  change (layerB machine inputCounter).forward memory
    (embeddingB machine inputCounter token) = _
  rw [layerB_forward_eq]
  congr 1
  exact residualB_eq_residualFromMemoryB machine inputCounter memory
    increments decrements counters invariant token legal

end AINew.Simulation.RouteB
