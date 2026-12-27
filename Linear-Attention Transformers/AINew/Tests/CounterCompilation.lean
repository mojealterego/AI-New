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
