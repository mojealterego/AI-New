# Counter-machine fragment relocation

## Purpose

Compositional compilation needs a way to move an already verified machine
fragment into a disjoint namespace before linking it with another fragment.
A collision in either labels or counters changes the transition semantics.

`AINew/Machine/CounterRelocation.lean` reserves the outer `none` slots and
embeds every original counter and label through `Option.some`:

- source label `l` becomes `some l`;
- source counter `c` becomes `some c`;
- the outer label `none` is terminal;
- the outer counter `none` is initialized to zero and never modified by the
  embedded fragment;
- output count is preserved.

The mapping is injective and keeps the original fragment's internal numbering
unchanged.

## Lean contracts

- `liftInstruction` relocates every instruction target and counter operand.
- `liftMachine` embeds the source machine under `some` and makes the outside
  label halt.
- `liftConfiguration` embeds the current label and counter store while
  assigning zero to the reserved outside counter.
- `step_lift` states exact one-step commutation:
  stepping the lifted machine is equal to lifting the result of the original
  step.
- `runFuel_lift` lifts both terminal statuses and proves that every bounded
  run preserves its status, mapped configuration and transition count.

The module is imported into the default `AINew` target. Compile-time examples
are in `AINew/Tests/CounterRelocation.lean`.

## Independent finite-state oracle

The Python oracle uses a concrete +1 offset as an executable representation
of the `Option.some` namespace embedding; index zero is reserved.

The 3-test suite covers:
- separation of reserved label/counter zero from the lifted fragment;
- one-step commutation across 1,944 configurations from 162 two-label,
  one-counter machines;
- bounded-run commutation across **11,664 executions** for fuel 0–5.

Execution evidence: the exact new relocation oracle and unittest source were
run against a local compatibility implementation of the existing
counter-machine contract: **3/3 PASS** normally and **3/3 PASS** with
`python -O`; `py_compile` passed. This is a targeted local harness, not a
full repository checkout run.

## Scope boundary

This relocation layer does not yet link two blocks, transfer a computed
result between their working registers, or implement primitive recursion and
μ-search on the flat machine. It is the namespace-isolation prerequisite for
those operations. Lean elaboration, clean build and kernel-check remain
pending because the pinned Lean/Lake toolchain is unavailable in the current
execution environment.
