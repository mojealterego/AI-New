# Additive, source-preserving register-copy macro

## Contract

`AINew/Machine/CounterCopy.lean` introduces a concrete 3-register,
6-label `CounterMachine` implementing:

\[
(S,D,T,O) \longmapsto (S,D+S,0,O)
\]

where:
- (S) is the source register;
- (D) is the destination register before copying;
- (T) is scratch and must start at zero;
- (O) is the global `Emit` history.

The source is preserved, the destination is incremented additively, scratch
returns to zero, and the output history is unchanged. The macro uses only
existing increment, zero/decrement and halt instructions.

## Instruction layout

| Label | Instruction | Meaning |
|---:|---|---|
| 0 | `zeroOrDecrement(source, 3, 1)` | Test/decrement source |
| 1 | `increment(destination, 2)` | Add one to destination |
| 2 | `increment(scratch, 0)` | Save one source unit in scratch |
| 3 | `zeroOrDecrement(scratch, 5, 4)` | Start restoration |
| 4 | `increment(source, 3)` | Restore one source unit |
| 5 | `halt` | Finish |

## Exact trace

The first pass consumes one source unit per three transitions:
1. decrement source;
2. increment destination;
3. increment scratch.

It then takes one zero-branch transition. Its exact cost is:

\[
T_{forward}=3n+1.
\]

The restoration pass consumes one scratch unit and restores one source unit
per two transitions, then takes one final zero-branch transition:

\[
T_{restore}=2n+1.
\]

The total is therefore:

\[
T_{copy}=(3n+1)+(2n+1)=5n+2.
\]

The Lean declarations are:
- `copy_forward_steps`;
- `copy_restore_steps`;
- `copy_restore_prefix_steps`;
- `copy_steps`;
- `runFuel_copy_exact`;
- `runFuel_copy_one_short`;
- `copy_register_bigStep`;
- `copy_register_part_correct`.

`runFuel_copy_exact` gives the complete endpoint:
`copyState 5 n (destination + n) 0 output`.

`runFuel_copy_one_short` proves that at budget (5n+1) the machine is
still at label 3 with source restored, destination updated and scratch zero.
The only remaining transition is the final zero-test into halt.

## Independent Python oracle

`scripts/counter_copy_oracle.py` implements the same six instruction states
independently. `scripts/tests/test_counter_copy_oracle.py` contains six tests
covering:
- exact execution and final register contents for source values 0–33;
- one-short fuel for source values 0–33;
- additive destination semantics over a 20×20 input grid;
- unchanged output history;
- rejection of negative, boolean and non-integral values;
- deterministic successors and the halt state.

The six tests passed in the isolated local harness both normally and under
`python -O`; both files passed `py_compile`. The complete repository test
suite has not been run as one checkout.

## Compiler integration boundary

This module provides the register-copy primitive needed by the next compiler
work. It is not yet a compiler for `leftProjection`, `rightProjection` or
`pair`: those require a verified Cantor-pairing/unpairing algorithm and
additional register arithmetic macros.

The Lean module and regression file are imported by the default
`AINew.lean` target. Lean 4.33.0 elaboration, `lake build` and kernel replay
remain **NOT RUN**. The declarations are SOURCE-READY, not PROOF-PASS.
