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


/-- The square-root decoder written explicitly in terms of Mathlib's formula. -/
def cantorUnpairBySqrt (code : Nat) : Nat × Nat :=
  let diagonal := Nat.sqrt code
  if code - diagonal * diagonal < diagonal then
    (code - diagonal * diagonal, diagonal)
  else
    (diagonal, code - diagonal * diagonal - diagonal)

/-- The explicit square-root decoder is definitionally Mathlib's Nat.unpair. -/
theorem cantorUnpairBySqrt_eq_nat_unpair (code : Nat) :
    cantorUnpairBySqrt code = Nat.unpair code := by
  rfl

/-- Pairing after square-root decoding is an exact identity. -/
theorem cantorPair_unpair (code : Nat) :
    cantorPair (cantorUnpairBySqrt code).1
      (cantorUnpairBySqrt code).2 = code := by
  rw [cantorUnpairBySqrt_eq_nat_unpair]
  exact Nat.pair_unpair code

/-- Square-root decoding after pairing is an exact identity. -/
theorem unpair_pair (left right : Nat) :
    cantorUnpairBySqrt (cantorPair left right) = (left, right) := by
  rw [cantorPair_eq_nat_pair, cantorUnpairBySqrt_eq_nat_unpair]
  exact Nat.unpair_pair left right


/-- Left projection decoded by the explicit square-root unpair algorithm. -/
def leftProjectionResult (code : Nat) : Nat :=
  (cantorUnpairBySqrt code).1

/-- Right projection decoded by the explicit square-root unpair algorithm. -/
def rightProjectionResult (code : Nat) : Nat :=
  (cantorUnpairBySqrt code).2

theorem leftProjectionResult_eq (code : Nat) :
    leftProjectionResult code = (Nat.unpair code).1 := by
  simp [leftProjectionResult, cantorUnpairBySqrt_eq_nat_unpair]

theorem rightProjectionResult_eq (code : Nat) :
    rightProjectionResult code = (Nat.unpair code).2 := by
  simp [rightProjectionResult, cantorUnpairBySqrt_eq_nat_unpair]

theorem leftProjectionResult_pair (left right : Nat) :
    leftProjectionResult (cantorPair left right) = left := by
  rw [leftProjectionResult_eq, cantorPair_eq_nat_pair]
  exact congrArg Prod.fst (Nat.unpair_pair left right)

theorem rightProjectionResult_pair (left right : Nat) :
    rightProjectionResult (cantorPair left right) = right := by
  rw [rightProjectionResult_eq, cantorPair_eq_nat_pair]
  exact congrArg Prod.snd (Nat.unpair_pair left right)

end AINew.Machine.CantorPairing
