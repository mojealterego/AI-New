import Mathlib
import AINew.Model.LinearAttention

/-!
# Rational nonlinear primitives

The formal transformer uses ReLU in its feed-forward network and a rational
clamp as the gate abstraction for delta-rule heads.
-/

namespace AINew.Model.Nonlinear

open AINew.Model.LinearAttention

universe u

/-- Rectified linear unit over exact rationals. -/
def relu (value : ℚ) : ℚ := max value 0

/-- Rational clamp to the closed interval [0, 1]. -/
def clamp01 (value : ℚ) : ℚ := max 0 (min value 1)

@[simp] theorem relu_zero : relu 0 = 0 := by
  simp [relu]

@[simp] theorem relu_nonneg (value : ℚ) : 0 ≤ relu value := by
  exact le_max_right value 0

theorem relu_of_nonneg {value : ℚ} (h : 0 ≤ value) : relu value = value := by
  exact max_eq_left h

theorem relu_of_nonpos {value : ℚ} (h : value ≤ 0) : relu value = 0 := by
  exact max_eq_right h

@[simp] theorem clamp01_zero : clamp01 0 = 0 := by
  norm_num [clamp01]

@[simp] theorem clamp01_one : clamp01 1 = 1 := by
  norm_num [clamp01]

theorem clamp01_nonneg (value : ℚ) : 0 ≤ clamp01 value := by
  exact le_max_left _ _

theorem clamp01_le_one (value : ℚ) : clamp01 value ≤ 1 := by
  exact max_le zero_le_one (min_le_right _ _)

theorem clamp01_of_mem {value : ℚ}
    (lower : 0 ≤ value) (upper : value ≤ 1) :
    clamp01 value = value := by
  simp [clamp01, min_eq_left upper, max_eq_right lower]

/-- An affine scalar gate over a finite rational input vector. -/
structure Gate (D : Type u) where
  weights : Vec D
  bias : ℚ

/-- Evaluate a gate and clamp its output to [0, 1]. -/
def Gate.eval [Fintype D] (gate : Gate D) (input : Vec D) : ℚ :=
  clamp01 (dotProduct gate.weights input + gate.bias)

/-- Every evaluated gate is nonnegative. -/
theorem Gate.eval_nonneg [Fintype D] (gate : Gate D) (input : Vec D) :
    0 ≤ gate.eval input := by
  exact clamp01_nonneg _

/-- Every evaluated gate is at most one. -/
theorem Gate.eval_le_one [Fintype D] (gate : Gate D) (input : Vec D) :
    gate.eval input ≤ 1 := by
  exact clamp01_le_one _

/-- A constant gate, represented by zero weights and a scalar bias. -/
def Gate.constant (value : ℚ) : Gate D :=
  { weights := fun _ => 0, bias := value }

@[simp] theorem Gate.eval_constant [Fintype D] (value : ℚ) (input : Vec D) :
    (Gate.constant value : Gate D).eval input = clamp01 value := by
  simp [Gate.eval, Gate.constant, dotProduct]

end AINew.Model.Nonlinear
