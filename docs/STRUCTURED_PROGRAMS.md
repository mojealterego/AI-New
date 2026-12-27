# Structural partial-recursive programs

## Scope

`AINew/Machine/StructuredProgram.lean` introduces a finite syntax tree whose
denotation is a partial function `Nat → Part Nat`. The syntax mirrors the
standard generators used by Mathlib's `Nat.Partrec`:

- `zero` and `successor`;
- `leftProjection` and `rightProjection`;
- `pair` and `compose`;
- `primitiveRecursion`;
- `mu` (unbounded minimization).

The single natural-number input uses the exact `Nat.pair` and `Nat.unpair`
encoding from the pinned Mathlib revision
`db584cd6d46c92f209a44c0f1c829460d327499d`.

## Denotational contracts

For `compose outer inner`, the inner partial function is evaluated first;
its result is passed to the outer program.

For `primitiveRecursion base step`, the input is decoded as `(a,n)`.
The base program receives `a`. At recursion index `i`, the step program
receives `(a,(i,previous))`. Every intermediate result remains inside
`Part`, so an undefined subcomputation makes the whole result undefined.

For `mu predicate`, the predicate receives `(a,candidate)`. The denotation
uses `Nat.rfind` over the predicate output being zero. The result is the least
candidate for which the predicate is defined and returns zero, provided all
earlier candidates are defined and return nonzero. If a candidate evaluation
is undefined, or no witness exists, the mathematical denotation can remain
undefined. The semantics contains no finite search cutoff.

## Formal result

`partrec_denote` proves by induction on the syntax that every program
denotes a Mathlib `Nat.Partrec` function. The proof uses the pinned
`Nat.Partrec` constructors for zero, successor, projections, pairing,
composition, primitive recursion and rfind. This establishes closure of this
AST under the standard partial-recursive generators; it does **not** yet
compile these programs into `CounterMachine`.

`AINew/Tests/StructuredProgram.lean` is imported by `AINew.lean`. It
contains examples for base operations, composition, pairing, and the general
partial-recursiveness certificate, including programs containing primitive
recursion and mu.

## Independent bounded oracle

- `scripts/structured_program_oracle.py` reproduces the pinned Mathlib
  natural pairing function and supplies a bounded executable AST evaluator.
- `scripts/tests/test_structured_program_oracle.py` has 8 tests covering
  pair/unpair round trips, base functions, composition order, identity from
  projections, primitive recursion, μ with a witness, search-bound reporting,
  and invalid inputs/fuel.
- Results on Python 3.13: **8/8 PASS** normally and **8/8 PASS** with
  `python -O`; both files pass `py_compile`.

The Python statuses are deliberately separate:
- `VALUE`: a value was found;
- `FUEL_EXHAUSTED`: the bounded evaluator ran out of its execution budget;
- `SEARCH_LIMIT`: the configured finite μ prefix had no witness.

`SEARCH_LIMIT` is not a claim of divergence or nontermination.

## Remaining proof and implementation work

- Elaborate the Lean module and examples with the pinned Lean 4.33.0.
- Compile each structural program to a finite counter machine.
- Prove preservation of partial results and divergence/undefinedness in both
  directions.
- Establish the full Minsky bridge for all supported constructors, including
  primitive recursion and μ-search.

Until those tasks are completed, this checkpoint is **SOURCE-READY** rather
than BUILD-PASS, PROOF-PASS, or Minsky-bridge complete.
