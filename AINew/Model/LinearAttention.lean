import Mathlib

/-!
# Exact-rational linear-attention primitives

This module defines the mathematical state and update operations used by
vanilla linear attention, normalized linear attention and the delta rule.
The definitions are independent of tokenization, decoding and training.

The arithmetic domain is ℚ. This is a formal model with unbounded precision;
it is not a floating-point deployment implementation.
-/

namespace AINew.Model.LinearAttention

universe u v

abbrev Vec (ι : Type u) := ι → ℚ
abbrev Matrix (Rows : Type u) (Cols : Type v) := Rows → Cols → ℚ

variable {ι : Type u}

/-- Exact dot product over a finite coordinate type. -/
def dotProduct [Fintype ι] (x y : Vec ι) : ℚ :=
  ∑ i : ι, x i * y i

variable {Rows : Type u} {Cols : Type v}

/-- Matrix-vector multiplication over exact rationals. -/
def matrixVectorProduct [Fintype Cols]
    (matrix : Matrix Rows Cols) (vector : Vec Cols) : Vec Rows :=
  fun row => ∑ column : Cols, matrix row column * vector column

/-- Outer product value times key transpose. -/
def outerProduct (value : Vec Rows) (key : Vec Cols) : Matrix Rows Cols :=
  fun row column => value row * key column

/-- Multiplication by the zero query returns the zero vector. -/
theorem matrixVectorProduct_zero [Fintype Cols]
    (matrix : Matrix Rows Cols) :
    matrixVectorProduct matrix (fun _ => 0) = fun _ => 0 := by
  funext row
  simp [matrixVectorProduct]

/-- Matrix-vector multiplication distributes over pointwise matrix addition. -/
theorem matrixVectorProduct_add [Fintype Cols]
    (left right : Matrix Rows Cols) (query : Vec Cols) :
    matrixVectorProduct (fun row column => left row column + right row column) query =
      fun row => matrixVectorProduct left query row + matrixVectorProduct right query row := by
  funext row
  simp [matrixVectorProduct, Finset.sum_add_distrib, add_mul]

/-- Reading a rank-one outer product is a dot product scaled by its value vector. -/
theorem matrixVectorProduct_outerProduct [Fintype Cols]
    (value : Vec Rows) (key query : Vec Cols) :
    matrixVectorProduct (outerProduct value key) query =
      fun row => value row * dotProduct key query := by
  funext row
  simp only [matrixVectorProduct, outerProduct, dotProduct]
  calc
    (∑ column : Cols, (value row * key column) * query column)
        = ∑ column : Cols, value row * (key column * query column) := by
            apply Finset.sum_congr rfl
            intro column hcolumn
            ring
    _ = value row * ∑ column : Cols, key column * query column := by
          rw [Finset.mul_sum]

/-- Linear-attention memory: accumulated value-key matrix and key sum. -/
structure Memory (Key : Type u) (Value : Type v) where
  state : Matrix Value Key
  keySum : Vec Key

variable {Key : Type u} {Value : Type v}

/-- Empty memory before any token has been processed. -/
def emptyMemory : Memory Key Value :=
  { state := fun _ _ => 0
    keySum := fun _ => 0 }

/-- State matrix obtained by folding all key/value pairs into a zero matrix. -/
def recurrentState : List (Vec Key × Vec Value) → Matrix Value Key
  | [] => fun _ _ => 0
  | (key, value) :: rest =>
      fun row column => value row * key column + recurrentState rest row column

/-- Parallel-form linear attention over the same list of key/value pairs. -/
def parallelRead [Fintype Key] :
    List (Vec Key × Vec Value) → Vec Key → Vec Value
  | [], _ => fun _ => 0
  | (key, value) :: rest, query =>
      fun row => value row * dotProduct key query + parallelRead rest query row

/-- The recurrent state read equals the parallel sum over all previous tokens. -/
theorem parallel_eq_recurrent [Fintype Key]
    (entries : List (Vec Key × Vec Value)) (query : Vec Key) :
    matrixVectorProduct (recurrentState entries) query = parallelRead entries query := by
  induction entries with
  | nil =>
      funext row
      simp [matrixVectorProduct, recurrentState, parallelRead]
  | cons entry rest ih =>
      rcases entry with ⟨key, value⟩
      change matrixVectorProduct
          (fun row column => value row * key column + recurrentState rest row column) query =
        (fun row => value row * dotProduct key query + parallelRead rest query row)
      calc
        matrixVectorProduct
            (fun row column => value row * key column + recurrentState rest row column) query
            =
          (matrixVectorProduct (outerProduct value key) query) +
            matrixVectorProduct (recurrentState rest) query := by
              simpa [outerProduct] using
                (matrixVectorProduct_add (outerProduct value key)
                  (recurrentState rest) query)
        _ =
          (fun row => value row * dotProduct key query) + parallelRead rest query := by
              rw [matrixVectorProduct_outerProduct, ih]
        _ = parallelRead ((key, value) :: rest) query := rfl

/-- Additive write used by vanilla and normalized linear attention. -/
def linearWrite (memory : Memory Key Value)
    (key : Vec Key) (value : Vec Value) : Memory Key Value :=
  { state := fun row column =>
      memory.state row column + value row * key column
    keySum := fun column => memory.keySum column + key column }

/-- The matrix entry written by linearWrite follows the outer-product formula. -/
@[simp] theorem linearWrite_state (memory : Memory Key Value)
    (key : Vec Key) (value : Vec Value) (row : Value) (column : Key) :
    (linearWrite memory key value).state row column =
      memory.state row column + value row * key column := rfl

/-- The key accumulator is updated by adding exactly the current key. -/
@[simp] theorem linearWrite_keySum (memory : Memory Key Value)
    (key : Vec Key) (value : Vec Value) (column : Key) :
    (linearWrite memory key value).keySum column =
      memory.keySum column + key column := rfl

/-- Vanilla readout S q. -/
def vanillaRead [Fintype Key]
    (memory : Memory Key Value) (query : Vec Key) : Vec Value :=
  matrixVectorProduct memory.state query



/-- A single additive write adds exactly one key-value contribution to a vanilla read. -/
theorem linearWrite_vanillaRead [Fintype Key]
    (memory : Memory Key Value) (key query : Vec Key) (value : Vec Value) :
    vanillaRead (linearWrite memory key value) query =
      fun row => vanillaRead memory query row + value row * dotProduct key query := by
  change
    matrixVectorProduct
      (fun row column => memory.state row column + value row * key column) query =
      fun row => matrixVectorProduct memory.state query row +
        value row * dotProduct key query
  calc
    matrixVectorProduct
        (fun row column => memory.state row column + value row * key column) query
        =
      (matrixVectorProduct memory.state query) +
        matrixVectorProduct (outerProduct value key) query := by
          simpa [outerProduct] using
            (matrixVectorProduct_add memory.state (outerProduct value key) query)
    _ = _ := by
          rw [matrixVectorProduct_outerProduct]


/-- Normalizer z dot q used by normalized linear attention. -/
def normalizer [Fintype Key]
    (memory : Memory Key Value) (query : Vec Key) : ℚ :=
  dotProduct memory.keySum query

/-- An additive write adds exactly one key-query term to the normalizer. -/
@[simp] theorem linearWrite_normalizer [Fintype Key]
    (memory : Memory Key Value) (key query : Vec Key) (value : Vec Value) :
    normalizer (linearWrite memory key value) query =
      normalizer memory query + dotProduct key query := by
  simp [normalizer, linearWrite, dotProduct, Finset.sum_add_distrib, add_mul]

/--
Normalized readout: inverse of z dot q multiplied by S q.

The inverse is total in ℚ (the inverse of zero is zero). The intended
construction must separately prove that the normalizer is strictly positive.
-/
def normalizedRead [Fintype Key]
    (memory : Memory Key Value) (query : Vec Key) : Vec Value :=
  fun row => (normalizer memory query)⁻¹ * vanillaRead memory query row

/-- The normalized read after one additive write has an explicit numerator and denominator. -/
theorem normalizedRead_after_linearWrite [Fintype Key]
    (memory : Memory Key Value) (key query : Vec Key) (value : Vec Value) :
    normalizedRead (linearWrite memory key value) query =
      fun row =>
        (normalizer memory query + dotProduct key query)⁻¹ *
          (vanillaRead memory query row + value row * dotProduct key query) := by
  funext row
  simp [normalizedRead, linearWrite_normalizer, linearWrite_vanillaRead]

/--
Normalized readout with its required positive-normalizer precondition made
explicit in the type. This is the preferred entry point for proof constructions.
-/
def normalizedReadPositive [Fintype Key]
    (memory : Memory Key Value) (query : Vec Key)
    (_positive : 0 < normalizer memory query) : Vec Value :=
  normalizedRead memory query

/-- A one-hot key selects exactly one memory column. -/
def oneHotKey [DecidableEq Key] (selected : Key) : Vec Key :=
  fun key => if key = selected then 1 else 0

/-- A one-hot query reads exactly the selected matrix column. -/
theorem matrixVectorProduct_oneHot [Fintype Cols] [DecidableEq Cols]
    (matrix : Matrix Rows Cols) (selected : Cols) :
    matrixVectorProduct matrix (oneHotKey selected) =
      fun row => matrix row selected := by
  funext row
  simp [matrixVectorProduct, oneHotKey]

/--
Delta-rule update:
S' = α S (I - β k kᵀ) + β v kᵀ.

The matrix product is expanded coordinate-wise, avoiding an implicit
choice of matrix multiplication conventions.
-/
def deltaWrite [Fintype Key] [DecidableEq Key]
    (decay strength : ℚ)
    (state : Matrix Value Key)
    (key : Vec Key) (value : Vec Value) : Matrix Value Key :=
  fun row column =>
    decay *
      (∑ inner : Key,
        state row inner *
          ((if inner = column then (1 : ℚ) else 0)
            - strength * key inner * key column))
    + strength * value row * key column

/-- With zero write strength, the delta rule only applies the decay gate. -/
theorem deltaWrite_zero_strength [Fintype Key] [DecidableEq Key]
    (decay : ℚ) (state : Matrix Value Key)
    (key : Vec Key) (value : Vec Value) :
    deltaWrite decay 0 state key value =
      fun row column => decay * state row column := by
  funext row
  funext column
  simp [deltaWrite]

/-- With zero decay, the delta rule writes only the scaled current outer product. -/
theorem deltaWrite_zero_decay [Fintype Key] [DecidableEq Key]
    (strength : ℚ) (state : Matrix Value Key)
    (key : Vec Key) (value : Vec Value) :
    deltaWrite 0 strength state key value =
      fun row column => strength * value row * key column := by
  funext row
  funext column
  simp [deltaWrite]

/-!
A one-hot delta write with α = 1 updates exactly one column by the convex
combination (1 - β) * old + β * value. All other columns are preserved.
-/
theorem deltaWrite_oneHot [Fintype Key] [DecidableEq Key]
    (strength : ℚ) (state : Matrix Value Key)
    (selected : Key) (value : Vec Value) :
    deltaWrite 1 strength state (oneHotKey selected) value =
      fun row column =>
        if column = selected then
          (1 - strength) * state row selected + strength * value row
        else state row column := by
  funext row
  funext column
  by_cases hColumn : column = selected
  · subst column
    have hsum :
        (∑ inner : Key,
          state row inner *
            ((if inner = selected then (1 : ℚ) else 0)
              - strength * oneHotKey selected inner * oneHotKey selected selected))
          = state row selected * (1 - strength) := by
      apply Finset.sum_eq_single selected
      · intro inner hInner hNe
        simp [oneHotKey, hNe]
      · simp [oneHotKey]
      · intro hNotMem
        exact (hNotMem (Finset.mem_univ _)).elim
    simp [deltaWrite, oneHotKey, hsum]
    ring
  · have hsum :
        (∑ inner : Key,
          state row inner *
            ((if inner = column then (1 : ℚ) else 0)
              - strength * oneHotKey selected inner * oneHotKey selected column))
          = state row column := by
      have hkey : oneHotKey selected column = 0 := by
        simp [oneHotKey, hColumn]
      rw [hkey]
      simp
    simp [deltaWrite, oneHotKey, hColumn, hsum]

/--
With α = β = 1 and a one-hot key, the delta rule overwrites the selected
column with the supplied value and leaves all other columns unchanged.
This is the exact column-write property used by the paper's RAM interpretation.
-/
theorem deltaWrite_oneHot_overwrite [Fintype Key] [DecidableEq Key]
    (state : Matrix Value Key) (selected : Key) (value : Vec Value) :
    deltaWrite 1 1 state (oneHotKey selected) value =
      fun row column => if column = selected then value row else state row column := by
  funext row
  funext column
  by_cases h : column = selected
  · subst column
    simp [deltaWrite, oneHotKey]
  · simp [deltaWrite, oneHotKey, h]

/-- Delta-rule readout S q. -/
def deltaRead [Fintype Key]
    (state : Matrix Value Key) (query : Vec Key) : Vec Value :=
  matrixVectorProduct state query

end AINew.Model.LinearAttention
