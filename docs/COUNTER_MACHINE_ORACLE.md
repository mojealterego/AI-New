# Counter-machine semantic oracle

## Purpose

`scripts/counter_machine_oracle.py` is an independently authored executable reference model for the contracts in `AINew/Machine/Counter.lean` and `AINew/Machine/Tokens.lean`. It is deliberately separate from Lean and uses explicit finite instruction tables, immutable configurations and exact natural-number arithmetic. It is not a Lean parser, elaborator, theorem prover or kernel checker.

## Semantic contract

- `Increment(c, l)` increments counter `c` and moves to label `l`.
- `ZeroOrDecrement(c, z, p)` moves to `z` without changing the store when counter `c` is zero; otherwise it decrements exactly once and moves to `p`.
- `Emit(l)` increments the output count once and moves to `l`.
- `Halt` has no successor.
- The input initializer sets exactly the designated input counter to the input value and starts with output zero.
- `run_fuel` inspects the current instruction when fuel is zero. It reports `HALTED` when the current label is already a halt instruction and `FUEL_EXHAUSTED` otherwise, preserving that configuration. A run that reaches a halt label on its final allowed transition is `HALTED`, not `FUEL_EXHAUSTED`.

`MachineToken` support mirrors BOS, unary input and generated step tokens. The token operation uses saturating natural subtraction exactly like Lean `Nat.sub`. The separate legality predicate rejects a generated decrement when its counter is zero; `next_token` never produces that illegal decrement.

## Reproduction

    python3 scripts/counter_machine_oracle.py --max-input 16
    python3 -m unittest scripts.tests.test_counter_machine_oracle -v
    python3 -O -m unittest scripts.tests.test_counter_machine_oracle -v

The standalone program validates identity and double for inputs 0–16 and addition for all pairs in that range: 34 identity/double cases plus 289 addition pairs, 323 total program cases.

## Verification performed locally

- The 11 new test methods passed **11/11** on Python 3.13.5, both normally and under `python -O`.
- Exhaustive token/step correspondence covered 162 two-label, one-counter machines and 972 configurations with counter values 0–2. Every generated token matched the direct machine step; generated decrement tokens satisfied the legality predicate; stop-token classification matched the destination instruction.
- Identity passed for inputs 0–16 with the exact transition formula `4n + 2` and output `n`.
- Double passed for inputs 0–16 with the exact transition formula `5n + 2` and output `2n`.
- Addition passed for every pair `(n,m)` with `0 ≤ n,m ≤ 8`, with transition count `4n + 4m + 3` and output `n + m`.
- The standalone run with `--max-input 32` passed 1,155 program cases: 66 identity/double cases and 1,089 addition pairs.
- `py_compile` succeeded for the new module and test module.

## Limits and remaining work

The finite tests are executable evidence for the Python reference model and its chosen examples; they do not prove the Lean implementation for all machines or all inputs. The 52-method repository-wide unittest suite has not been run as one command after this addition. Lean 4.33.0 elaboration, `lake build`, kernel checking and the proof-dependency audit remain **NOT RUN** because Lean/Lake are unavailable in the active environment. Gate 2 remains open until the corresponding Lean examples and the entire project build are checked with the pinned toolchain.

## Fuel monotonicity checkpoint

The Lean counter semantics now includes two source-level theorems:
`runFuel_halted_mono` proves stability after adding one transition, and
`runFuel_halted_mono_add` lifts that result by induction to **any additional
natural-number fuel budget**. If a bounded execution has returned
`RunResult.halted final`, every larger budget returns the same final
configuration. The proof separates the zero-fuel case from the recursive
transition case. It does not identify fuel exhaustion with divergence.

The Python regression module now contains a twelfth test method. It checks
identity and double for inputs 0–12 and addition for all 81 pairs in 0–8:
exact budgets halt; budgets larger by 1, 2 and 9 preserve the entire final
configuration and transition count; a budget one transition shorter remains
`FUEL_EXHAUSTED`. This is an independent executable check of the reference
model, not a Lean proof.

**Execution status for this addition:** source and test are committed, but the
new twelfth method and the Lean theorem have not been executed in this session.
The full repository suite and Lean elaboration remain pending.

## Terminal-state invariants

The Lean source now states two additional contracts:

- `runFuel_halted_final_is_halt`: a result tagged `halted` points to a configuration whose current instruction is `halt`.
- `runFuel_exhausted_current_is_nonhalt`: a result tagged `fuelExhausted` points to a configuration whose current instruction is not `halt`.

A new finite exhaustive oracle test checks these status invariants independently. It covers 162 two-label, one-counter machines, 1,944 configurations (both labels, counter values 0–2 and output values 0 or 7), and 11,664 bounded executions with fuel 0–5. It also checks the transition-count contract: a halted result uses no more than its budget; a fuel-exhausted result has consumed exactly its budget.

**Execution status (27 December 2026):** the 13-method oracle/test module was reconstructed in an isolated temporary harness from the current remote main files. Result: **13/13 PASS** with normal Python and **13/13 PASS** under `python -O`; both modules passed `py_compile`. The standalone identity/double/addition sweep with `--max-input 32` also passed **1,155/1,155** program cases. This validates the Python model/test logic in the isolated harness, but is not a full checkout test run. The complete 54-method repository suite remains pending. The Lean theorems remain source-only and have not been elaborated or kernel-checked.

## Bounded/unbounded evaluation bridge

The Lean semantics now contains a two-way bridge between `runFuel` and Mathlib's pinned `StateTransition.eval`:

- `runFuel_halted_mem_eval`: a bounded result tagged `halted final` implies that `final` belongs to the unbounded evaluator's `Part` result.
- `eval_mem_runFuel_halted`: every state in the unbounded evaluator's result is reached by some finite fuel budget that returns `halted` with that state.
- `runUntilHalt_mem_iff_runFuel_halted`: an output belongs to the unbounded output function exactly when there are a finite fuel budget and a halted configuration with that output.

The proof uses the pinned Mathlib contracts `StateTransition.mem_eval` and `StateTransition.evalInduction`, plus `Part.mem_map_iff`. It does not infer nontermination from any finite fuel exhaustion.

A separate test method compares the bounded interpreter with an explicitly materialized finite transition trace over the same small-machine space: **162 machines, 1,944 initial configurations and 11,664 bounded runs** (fuel 0–5). The independent trace harness was executed and matched all **11,664/11,664** cases. The new unittest method itself has not yet been executed as part of the Python test module.
