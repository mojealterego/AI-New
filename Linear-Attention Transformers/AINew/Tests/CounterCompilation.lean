import AINew.Machine.CounterCompilation

open AINew.Machine.Counter
open AINew.Machine.StructuredProgram
open AINew.Machine.StructuredProgram.CounterCompiler

/-! ## Primitive compiler contracts -/

example (input : Nat) :
    0 ∈ denoteCompiled zeroCompiled input :=
  zeroCompiled_correct input

example (input : Nat) :
    input + 1 ∈ denoteCompiled successorCompiled input :=
  successorCompiled_correct input

/-- The compiler recognizes the Zero AST node. -/
example : (compileSupported Program.zero).isSome = true := by
  rfl

/-- The compiler recognizes the Successor AST node. -/
example : (compileSupported Program.successor).isSome = true := by
  rfl

/-- A composition of supported leaves lowers to the existing counter linker. -/
example :
    ∃ compiled,
      compileSupported (Program.compose Program.successor Program.zero) =
        some compiled := by
  exact ⟨composeCompiled successorCompiled zeroCompiled, rfl⟩

/-- Nested compositions remain supported when both children are supported. -/
example :
    (compileSupported
      (Program.compose Program.successor
        (Program.compose Program.successor Program.zero))).isSome = true := by
  rfl

/-! ## Unsupported constructors fail closed -/

example : (compileSupported Program.leftProjection).isNone = true := by
  rfl

example : (compileSupported Program.rightProjection).isNone = true := by
  rfl

example :
    (compileSupported (Program.pair Program.zero Program.successor)).isNone = true := by
  rfl

example :
    (compileSupported
      (Program.primitiveRecursion Program.zero Program.successor)).isNone = true := by
  rfl

example : (compileSupported (Program.mu Program.zero)).isNone = true := by
  rfl


/-! ## Register-linking semantics for compiled composition -/

/-- The inner result register is wired to the outer input register. -/
example :
    (composeCompiled successorCompiled zeroCompiled).inputCounter =
      Sum.inl zeroCompiled.inputCounter := rfl

/-- The linked package exposes the outer result register as its result. -/
example :
    (composeCompiled successorCompiled zeroCompiled).resultCounter =
      Sum.inr successorCompiled.resultCounter := rfl

/-- Zero followed by Successor computes one after machine linking. -/
example :
    1 ∈ denoteCompiled (composeCompiled successorCompiled zeroCompiled) 23 :=
  composeCompiled_preserves_values
    successorCompiled zeroCompiled 23 0 1
    (zeroCompiled_correct 23)
    (successorCompiled_correct 0)

/-- Nested linked compositions preserve the designated register result. -/
example :
    2 ∈ denoteCompiled
      (composeCompiled successorCompiled
        (composeCompiled successorCompiled zeroCompiled)) 91 := by
  apply composeCompiled_preserves_values
    successorCompiled (composeCompiled successorCompiled zeroCompiled)
    91 1 2
  · exact composeCompiled_preserves_values
      successorCompiled zeroCompiled 91 0 1
      (zeroCompiled_correct 91)
      (successorCompiled_correct 0)
  · exact successorCompiled_correct 1


/-! ## Source-AST to compiled-register semantic preservation -/

/-- The AST denotation and the linked compiler agree for Successor after Zero. -/
example :
    1 ∈ denoteCompiled
      (composeCompiled successorCompiled zeroCompiled) 23 := by
  apply compileSupported_preserves_defined_results
    (Program.compose Program.successor Program.zero)
    (composeCompiled successorCompiled zeroCompiled)
    (by rfl)
    23 1
  simp [denote]

/-- Forward preservation also holds for a nested supported composition. -/
example :
    2 ∈ denoteCompiled
      (composeCompiled successorCompiled
        (composeCompiled successorCompiled zeroCompiled)) 91 := by
  apply compileSupported_preserves_defined_results
    (Program.compose Program.successor
      (Program.compose Program.successor Program.zero))
    (composeCompiled successorCompiled
      (composeCompiled successorCompiled zeroCompiled))
    (by rfl)
    91 2
  simp [denote]

