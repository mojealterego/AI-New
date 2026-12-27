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


/-! ## Exact source/compiled Part equivalence for the supported subset -/

/-- Zero has the same defined output in the source AST and compiled machine. -/
example :
    (0 ∈ denote Program.zero 17) ↔
      (0 ∈ denoteCompiled zeroCompiled 17) :=
  compileSupported_correct_iff
    Program.zero zeroCompiled rfl 17 0

/-- Successor has the same defined output in the source AST and compiled machine. -/
example :
    (18 ∈ denote Program.successor 17) ↔
      (18 ∈ denoteCompiled successorCompiled 17) :=
  compileSupported_correct_iff
    Program.successor successorCompiled rfl 17 18

/-- Source and compiled Part membership agree for Zero followed by Successor. -/
example :
    (1 ∈ denote (Program.compose Program.successor Program.zero) 23) ↔
      (1 ∈ denoteCompiled
        (composeCompiled successorCompiled zeroCompiled) 23) :=
  compileSupported_correct_iff
    (Program.compose Program.successor Program.zero)
    (composeCompiled successorCompiled zeroCompiled) rfl 23 1

/-- Source and compiled Part membership agree for a nested supported composition. -/
example :
    (2 ∈ denote
      (Program.compose Program.successor
        (Program.compose Program.successor Program.zero)) 91) ↔
      (2 ∈ denoteCompiled
        (composeCompiled successorCompiled
          (composeCompiled successorCompiled zeroCompiled)) 91) :=
  compileSupported_correct_iff
    (Program.compose Program.successor
      (Program.compose Program.successor Program.zero))
    (composeCompiled successorCompiled
      (composeCompiled successorCompiled zeroCompiled)) rfl 91 2

/-- Every AST accepted by the current compiler pass is total. -/
example (program : Program) (compiled : CompiledProgram)
    (hCompile : compileSupported program = some compiled) (input : Nat) :
    ∃ output, output ∈ denote program input :=
  compileSupported_total program compiled hCompile input

