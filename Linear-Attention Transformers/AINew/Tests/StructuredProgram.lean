import AINew.Machine.StructuredProgram

open AINew.Machine.StructuredProgram

/-!
# Structural-program regression examples

These examples exercise the executable base cases and ensure that every
syntax constructor, including primitive recursion and mu-search, receives
the Mathlib partial-recursiveness certificate.
-/

example : denote Program.zero 17 = Part.some 0 := rfl

example : denote Program.successor 6 = Part.some 7 := rfl

example :
    denote Program.leftProjection 0 =
      Part.some (Nat.unpair 0).1 := rfl

example :
    denote Program.rightProjection 0 =
      Part.some (Nat.unpair 0).2 := rfl

example :
    denote (Program.compose Program.successor Program.zero) 42 =
      Part.some 1 := by
  simp [denote]

example :
    denote (Program.pair Program.zero Program.successor) 42 =
      Part.some (Nat.pair 0 43) := by
  simp [denote]

example (program : Program) :
    Nat.Partrec (denote program) :=
  partrec_denote program

example :
    Nat.Partrec (denote (Program.primitiveRecursion Program.zero Program.successor)) :=
  partrec_denote _

example :
    Nat.Partrec (denote (Program.mu Program.zero)) :=
  partrec_denote _
