import AINew.Machine.CounterSquare
import AINew.Machine.CounterCompare
import AINew.Machine.CounterMinMax

/-!
# Cantor pairing arithmetic contract

The branch formula is kept explicit so the compiler can lower it through
comparison, multiplication and addition without silently substituting a
different pairing convention.
-/

namespace AINew.Machine.CantorPairing

/-- The two polynomial branches of Mathlib's natural-number pairing. -/
def cantorPairLeftBranch (left right : Nat) : Nat :=
  right * right + left

def cantorPairRightBranch (left right : Nat) : Nat :=
  left * left + left + right

/-- Explicit branch selection for the Cantor pairing convention. -/
def cantorPair (left right : Nat) : Nat :=
  if left < right then
    cantorPairLeftBranch left right
  else
    cantorPairRightBranch left right

/-- The branch predicate is total and deterministic. -/
theorem cantorPair_cases (left right : Nat) :
    cantorPair left right =
      if left < right then
        right * right + left
      else
        left * left + left + right := by
  rfl

/-- Left branch is used exactly when the first coordinate is smaller. -/
theorem cantorPair_left_branch (left right : Nat) (h : left < right) :
    cantorPair left right = right * right + left := by
  simp [cantorPair, h, cantorPairLeftBranch]

/-- Right branch is used exactly when the first coordinate is not smaller. -/
theorem cantorPair_right_branch (left right : Nat) (h : ¬ left < right) :
    cantorPair left right = left * left + left + right := by
  simp [cantorPair, h, cantorPairRightBranch]

/-- The explicit formula is the pinned Mathlib pairing definition. -/
theorem cantorPair_eq_nat_pair (left right : Nat) :
    cantorPair left right = Nat.pair left right := by
  by_cases h : left < right <;>
    simp [cantorPair, cantorPairLeftBranch, cantorPairRightBranch, h, Nat.pair]

/-- The pairing result is nonnegative in both branches by construction. -/
theorem cantorPair_nonnegative (left right : Nat) :
    0 ≤ cantorPair left right := by
  exact Nat.zero_le _

/-- Boundary regression for the diagonal. -/
theorem cantorPair_diagonal (n : Nat) :
    cantorPair n n = n * n + n + n := by
  simp [cantorPair, cantorPairRightBranch]

end AINew.Machine.CantorPairing
