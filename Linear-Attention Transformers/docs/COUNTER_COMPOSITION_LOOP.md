# Exact counter-machine transfer-loop semantics

## Contract

The sequential linker implements a value handoff from the first fragment's
designated result register to the second fragment's designated input register.

For source value \(n\), it performs exactly:

\[
T_{\mathrm{handoff}}(n)=2n+1
\]

The first \(n\) cycles each contain:
1. a decrement of the source register at the first fragment's halt site;
2. an increment of the destination register in the transfer controller.

The final transition observes source zero and enters the second fragment's
start label.

After the complete handoff:
- the source register is zero;
- the destination register is its previous value plus \(n\);
- every other register in both fragments is unchanged;
- the global output counter is unchanged by the transfer controller.

The second fragment then determines the resulting bounded-run status:
- if its start instruction is halt, the exact handoff budget returns
  `RunResult.halted`;
- otherwise it returns `RunResult.fuelExhausted` at the second start,
  because no fuel remains for the second fragment's first transition.

With one transition less, the machine is still at the first fragment's halt
site, after all decrement/increment pairs but before the final zero branch.
Its source register is already zero, its target register already contains
the incremented value, and the result is `fuelExhausted`.

## Formalization

`AINew/Machine/CounterCompositionLoop.lean` introduces:

- `TransferStores`: pair of disjoint register stores;
- `decrementStore` and `incrementStore`: single-register updates;
- `transferStores`: the recursive store transformation after \(n\) cycles;
- `transferStores_first_zero`: exact source-register exhaustion;
- `transferStores_second_add`: exact additive target update;
- `transferStores_first_other` and `transferStores_second_other`:
  preservation of all non-selected registers;
- `Steps`: an inductive trace indexed by its exact transition count;
- `runFuel_of_steps`: connects an exact finite trace to the zero-fuel
  observation at its endpoint;
- `transfer_loop_steps`: the complete \(2n+1\)-step handoff trace;
- `transfer_loop_prefix_steps`: the \(2n\)-step prefix before the final
  zero branch;
- `runFuel_transfer_loop`: exact-budget endpoint theorem;
- `runFuel_transfer_loop_status`: exact-budget status theorem;
- `runFuel_transfer_loop_one_short`: one-short budget theorem.
- `FirstNamespaceTrace` and `firstNamespaceTrace_iff_steps`: reverse equivalence for first-fragment traces constrained to remain in the first namespace;
- `steps_second_fragment_iff`: reverse equivalence for traces remaining in the second namespace;
- `step_transfer_inv` and `step_first_halt_inv`: inverse transfer and halt-boundary classifiers;
- `Steps.final_unique` and `Steps.length_unique_of_halted_final`: uniqueness of terminal endpoint and exact length;
- `transfer_loop_terminal_trace_unique`: reverse transfer theorem when the second start instruction is halt.
- `SequentialLinkedRun`: decomposition grammar for ordinary first steps, complete transfer rounds and zero-exit plus arbitrary finite second suffix;
- `SequentialLinkedRun.sound`: exact linked trace from a decomposition certificate;
- `steps_compose_decompose`: complete reverse decomposition for FIRST-start to SECOND-end traces, including active second endpoints;
- `steps_second_preserves_first`: first-store preservation over the entire second-component suffix.

Compile-time examples are in `AINew/Tests/CounterCompositionLoop.lean`, and
both Lean modules are imported by the default `AINew.lean` target.

## Regression evidence

The composition oracle test module now has ten methods. The added exact-boundary
test checks source values 0–256 against three pre-existing target values
(0, 3 and 11): **771 exact-budget runs** and **771 one-short runs**. It checks
the transition count, phase, label, source/target stores and output counter.

The earlier isolated transfer-loop harness passed **6/6 tests** before the full trace-decomposition tests were added. The new decomposition methods have not been executed in this session. The repository's complete 76-method unittest suite has not been run, nor has the exact remote test module been executed as a full checkout.

## Verification limits

The Lean source is committed and imported, but Lean 4.33.0/Lake is unavailable
in the current environment. Therefore elaboration, `lake build` and kernel
checking are **NOT RUN**. The declarations are SOURCE-READY only, not
BUILD-PASS or PROOF-PASS. The next required verification is the pinned Lean
build and kernel replay, followed by the full 76-method Python suite.

## Phase-complete prefix decomposition

`SequentialLinkedPrefix` now handles any finite linked prefix beginning in FIRST. Its endpoints may be in FIRST (`stopFirst`), midway through TRANSFER after the source decrement (`stopTransfer`), after any number of full transfer rounds (`transferRound`), or in SECOND after a zero-exit (`enterSecond`). `SequentialLinkedPrefix.sound` maps the certificate to a `Steps` trace; `steps_from_second_decompose` inverts arbitrary SECOND suffixes; `steps_compose_prefix_decompose` recovers the full certificate from every finite linked prefix, independent of endpoint phase. Lean regressions cover a zero-step FIRST endpoint, a partial TRANSFER endpoint and an active SECOND endpoint. See `docs/COUNTER_FULL_DECOMPOSITION.md` for the exact grammar and proof boundary.
