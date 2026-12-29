# Structural-program compilation to counter machines

## Compiler ABI

`AINew/Machine/CounterCompilation.lean` introduces
`CompiledProgram`, an existentially typed package containing:

- a counter type and instruction-label type;
- the corresponding deterministic `CounterMachine`;
- an explicit `inputCounter`;
- an explicit `resultCounter`;
- a decidable equality instance for its counter type.

The compiled semantics reads the final value from `resultCounter` through
`runUntilHaltRegister`. It does not confuse the global `Emit` output field
with the mathematical value of a partial-recursive function.

## Primitive lowerings

### Zero

`zeroMachine` halts immediately. The designated result counter is untouched
and therefore zero. `zeroCompiled_correct` proves that zero is a member of
the compiled `Part Nat` result for every input.

### Successor

`successorMachine` uses:
- counter 0 as input;
- counter 1 as result;
- label 0 for zero-test/decrement of the input;
- label 1 for incrementing the result and returning to label 0;
- label 2 for the final increment on the zero branch;
- label 3 for halt.

The source input is consumed; the result register becomes input + 1. This primitive is now complemented by the independent source-preserving copy macro in `CounterCopy.lean`, which retains its source and adds it to a destination.
`successor_register_bigStep_aux` proves the register result for arbitrary
input and accumulator. `successorCompiled_correct` connects it to the
unbounded `Part` evaluator.

The machine does not use `Emit`; the result is in the designated counter.

## Composition linker

`composeCompiled outer inner` calls the existing linker with:
- first component = inner machine;
- second component = outer machine;
- handoff source = inner result register;
- handoff destination = outer input register;
- external input = the inner input register;
- final result = the outer result register.

The composed counter type is `Sum inner.Counter outer.Counter`, so the
register namespaces remain disjoint. The compiled ABI exposes the input as
`Sum.inl inner.inputCounter` and the result as `Sum.inr outer.resultCounter`.

`step_shiftOutput` and `RegisterBigStep.output_shift` prove that adding a
constant to the shared Emit-history field commutes with execution and does not
change a designated counter result. This is required because the outer
component begins with the output history produced by the inner component.

`RegisterBigStep.to_steps` extracts an exact component trace and a terminal
configuration. `composeCompiled_registerBigStep` then combines the inner
trace, the exact `2*n+1` linker handoff and the shifted outer trace.
`composeCompiled_preserves_values` proves the forward result-preservation
lemma used by the AST induction:

\[
m \in \llbracket inner \rrbracket(input)
\land
n \in \llbracket outer \rrbracket(m)
\Rightarrow
n \in \llbracket compose(outer,inner) \rrbracket_{machine}(input).
\]

## AST compiler coverage

`compileSupported` currently accepts:

| AST constructor | Status |
|---|---|
| `Program.zero` | Compiled |
| `Program.successor` | Compiled |
| `Program.compose outer inner` | Compiled recursively when both children compile |
| `Program.leftProjection` | Explicitly unsupported (`none`) |
| `Program.rightProjection` | Explicitly unsupported (`none`) |
| `Program.pair` | Explicitly unsupported (`none`) |
| `Program.primitiveRecursion` | Explicitly unsupported (`none`) |
| `Program.mu` | Explicitly unsupported (`none`) |

Unsupported constructors fail closed. No placeholder machine is returned.

`compileSupported_preserves_defined_results` proves the forward direction
for every accepted AST term. `compileSupported_total` proves that every
accepted source term is total: the accepted leaves are Zero and Successor,
and Composition of total source terms remains total under `Part.bind`.
`compileSupported_reflects_defined_results` proves the reverse direction by
using `Part.mem_unique` to identify the compiled result with the unique source
result. `compileSupported_correct_iff` combines both directions into exact
Part-membership equivalence for every accepted AST term. The Composition
case uses `Part.mem_bind_iff` and `composeCompiled_preserves_values`.

The supported subset is total, so the exact Part equivalence also
establishes that no accepted source computation or compiled machine diverges.
This does not extend to unsupported partial constructors such as μ-search or
primitive recursion until their lowerings and preservation theorems exist.

## Regression coverage

`AINew/Tests/CounterCompilation.lean` is part of the default `AINew.lean`
target. It checks:
- Zero and Successor result membership for arbitrary inputs;
- compilation of Zero and Successor;
- one-level and nested composition package generation;
- the input/result register wiring of the linker;
- semantic preservation for Zero→Successor and nested Successor composition;
- explicit rejection of both projections, Pair, primitive recursion and mu.

## Reusable register-copy macro

`AINew/Machine/CounterCopy.lean` supplies a 3-register additive copy primitive. It maps `(source, destination, scratch, output)` to `(source, destination + source, 0, output)`, preserving the source and Emit history. Its exact budget is `5*n+2`; the one-short theorem reaches the final zero-test after `5*n+1` transitions. `AINew/Machine/CounterArithmetic.lean` now also provides a four-register multiplication macro. It preserves the multiplicand, consumes the multiplier, adds their product to an accumulator, clears scratch and preserves Emit history; its exact cost is `b*(5*a+3)+1`. Cantor pairing/unpairing still requires comparison, square-root/decode logic and the full composition into `compileSupported`.

Detailed arithmetic contract: `docs/COUNTER_ARITHMETIC_MULTIPLY.md`.

## Reusable comparison macro

`AINew/Machine/CounterCompare.lean` supplies a six-register natural-number comparator with result codes 0 (LT), 1 (EQ) and 2 (GT). It preserves the input registers, uses a permanent zero sentinel for the controller jump, restores both scratch counters to zero, and provides an exact piecewise transition budget. Its result is connected to register-valued `Part` semantics by `compare_part_correct`. Detailed contract: `docs/COUNTER_COMPARE_MACRO.md`.

## Reusable saturating subtraction and extrema macros

`CounterSubtract.lean` computes `max(left-right,0)` in R0 and records the post-termination right residual in R1. Its exact cost is `2*right+1` when `right≤left`, otherwise `2*left+2`. It is destructive, so callers must copy operands first when they need preservation. Detailed contract: `docs/COUNTER_SUBTRACT_MACRO.md`.

`CounterMinMax.lean` computes both extrema in one pass: `R2 += Nat.min(left,right)` and `R3 += Nat.max(left,right)`, while consuming R0/R1. `counterMin_eq_nat_min` and `counterMax_eq_nat_max` prove that the machine's result functions are exactly Mathlib's `Nat.min` and `Nat.max`. Its exact cost is `2*(left+right)+2`. Detailed contract: `docs/COUNTER_MINMAX_MACRO.md`. Neither arithmetic macro has been wired into `compileSupported` yet.

## Exact proof boundary

This source-level compiler pass has an exact bidirectional `Part`-membership
contract for its accepted subset, but is not yet a complete Minsky compiler.
The declarations remain uncompiled in the pinned Lean environment.

Still open:
- verified compilation of both projections;
- a verified pairing/unpairing macro for `Nat.pair` (the additive source-preserving register-copy primitive now exists in `CounterCopy.lean`);
- general primitive-recursion loop construction;
- unbounded minimization/μ-search compilation;
- verified lowering of every `Program` constructor and preservation of both
  definedness and undefinedness across the full partial-recursive AST.

Lean 4.33.0 elaboration, `lake build` and kernel replay have not run in the
current environment. The declarations are SOURCE-READY, not PROOF-PASS.
