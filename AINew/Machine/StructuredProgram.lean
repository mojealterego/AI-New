import Mathlib.Computability.Partrec

/-!
# Structural programs for partial natural-number computation

Programs use one natural-number input, with pairs encoded by Nat.pair and
decoded by Nat.unpair. The syntax mirrors the standard generators of partial
recursive functions: zero, successor, projections, pairing, composition,
primitive recursion and unbounded minimization.

The denotation is a Mathlib Part-valued function. A failed or unbounded
minimization remains undefined; finite search bounds are not introduced into
the mathematical semantics.
-/

namespace AINew.Machine.StructuredProgram

/-- Finite syntax for the standard partial-recursive construction schemes. -/
inductive Program where
  | zero
  | successor
  | leftProjection
  | rightProjection
  | pair (left right : Program)
  | compose (outer inner : Program)
  | primitiveRecursion (base step : Program)
  | mu (predicate : Program)
  deriving Repr, DecidableEq

/--
Interpret a structural program as a partial function on natural-number codes.

For primitive recursion, the input is Nat.pair a n and the step program
receives Nat.pair a (Nat.pair i previous). For mu, the predicate receives
Nat.pair a candidate and the result is the least candidate mapped to zero.
-/
def denote : Program → Nat → Part Nat
  | .zero => fun _ => Part.some 0
  | .successor => fun n => Part.some n.succ
  | .leftProjection => fun n => Part.some (Nat.unpair n).1
  | .rightProjection => fun n => Part.some (Nat.unpair n).2
  | .pair left right => fun n =>
      Nat.pair <$> denote left n <*> denote right n
  | .compose outer inner => fun n =>
      denote inner n >>= denote outer
  | .primitiveRecursion base step =>
      Nat.unpaired fun a n =>
        n.rec (denote base a) fun i previous => do
          let value ← previous
          denote step (Nat.pair a (Nat.pair i value))
  | .mu predicate => fun a =>
      Nat.rfind fun candidate =>
        (fun value => value = 0) <$> denote predicate (Nat.pair a candidate)

/-- Every syntactically generated program denotes a partial-recursive function. -/
theorem partrec_denote : ∀ program : Program, Nat.Partrec (denote program)
  | .zero => by
      change Nat.Partrec (pure 0)
      exact Nat.Partrec.zero
  | .successor => by
      change Nat.Partrec Nat.succ
      exact Nat.Partrec.succ
  | .leftProjection => by
      change Nat.Partrec (fun n : Nat => pure (Nat.unpair n).1)
      exact Nat.Partrec.left
  | .rightProjection => by
      change Nat.Partrec (fun n : Nat => pure (Nat.unpair n).2)
      exact Nat.Partrec.right
  | .pair left right =>
      (partrec_denote left).pair (partrec_denote right)
  | .compose outer inner =>
      (partrec_denote outer).comp (partrec_denote inner)
  | .primitiveRecursion base step =>
      Nat.Partrec.prec (partrec_denote base) (partrec_denote step)
  | .mu predicate =>
      Nat.Partrec.rfind (partrec_denote predicate)

/-- Apply a structural program to a pair of natural-number arguments. -/
def denote₂ (program : Program) (left right : Nat) : Part Nat :=
  denote program (Nat.pair left right)

/-- The binary view is partial-recursive whenever the unary coded program is. -/
theorem partrec_denote₂ (program : Program) :
    Nat.Partrec (fun code : Nat => denote program code) :=
  partrec_denote program

end AINew.Machine.StructuredProgram
