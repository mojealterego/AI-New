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

/-- Linear-attention memory: accumulated value-key matrix and key sum. -/
structure Memory (Key : Type u) (Value : Type v) where
  state : Matrix Value Key
  keySum : Vec Key

variable {Key : Type u} {Value : Type v}

/-- Empty memory before any token has been processed. -/
def emptyMemory : Memory Key Value :=
  { state := fun _ _ => 0
    keySum := fun _ => 0 }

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

/-- Normalizer z dot q used by normalized linear attention. -/
def normalizer [Fintype Key]
    (memory : Memory Key Value) (query : Vec Key) : ℚ :=
  dotProduct memory.keySum query

/--
Normalized readout: inverse of z dot q multiplied by S q.

The inverse is total in ℚ (the inverse of zero is zero). The intended
construction must separately prove that the normalizer is strictly positive.
-/
def normalizedRead [Fintype Key]
    (memory : Memory Key Value) (query : Vec Key) : Vec Value :=
  fun row => (normalizer memory query)⁻¹ * vanillaRead memory query row

/--
Normalized readout with its required positive-normalizer precondition made
explicit in the type. This is the preferred entry point for proof constructions.
-/
def normalizedReadPositive [Fintype Key]
    (memory : Memory Key Value) (query : Vec Key)
    (_positive : 0 < normalizer memory query) : Vec Value :=
  normalizedRead memory query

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

/-- Delta-rule readout S q. -/
def deltaRead [Fintype Key]
    (state : Matrix Value Key) (query : Vec Key) : Vec Value :=
  matrixVectorProduct state query

end AINew.Model.LinearAttention
