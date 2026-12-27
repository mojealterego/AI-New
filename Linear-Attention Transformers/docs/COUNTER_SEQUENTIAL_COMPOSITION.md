# Sequential composition of counter-machine traces

## Composition contract

The linker combines two deterministic counter machines using disjoint
counter namespaces (`Sum FirstCounter SecondCounter`) and disjoint labels
(`CompositionLabel.first`, `second`, and `transfer`).

A sequential execution is described by three finite traces:

1. The first machine runs from `firstInitial` to `firstFinal`.
   The final first-machine instruction must be `halt`, and the designated
   result register must contain \(n\).
2. The linker transfers exactly \(n\) into the selected second input
   register in \(2n+1\) transitions.
3. The second machine runs from its exact post-transfer initial configuration
   to `secondFinal`.

The complete linked trace has length

\[
T = T_1 + (2n+1) + T_2.
\]

The second component's initial configuration is constrained to:
- label = `second.start`;
- counter store = the second store after the exact transfer;
- output = the first component's final output.

The output counter is shared. Thus `Emit` instructions in the first component
are preserved into the second component; the linker does not clear or
reconstruct the output history.

## Formal results

`AINew/Machine/CounterCompositionLoop.lean` now contains:

- `Steps.append`: concatenates two exact traces with a shared endpoint.
- `steps_first_fragment`: transports any finite first-component trace into
  the linked machine. The first-component halt instruction is excluded from
  the trace because the linker replaces it with the transfer controller.
- `steps_second_fragment`: transports any finite second-component trace,
  including its terminal halt, into the linked machine.
- `compose_steps_of_sequential_steps`: proves the full linked trace by
  concatenating first trace, transfer trace, and second trace.
- `runFuel_compose_of_sequential_steps`: proves that the exact combined
  budget agrees with the zero-fuel observation at the final linked state.
- `runFuel_compose_halted`: if the second trace ends at halt, the exact
  combined budget returns `RunResult.halted`.
- `runFuel_compose_exhausted`: if the second trace ends at a non-halt
  instruction, the exact combined budget returns `RunResult.fuelExhausted`
  at that final linked state.
- `runUntilHalt_compose_mem`: if both component traces are finite and the
  second trace ends at halt, the final output belongs to the linked machine's
  unbounded `Part` output. This uses the existing equivalence between
  `runFuel` and `StateTransition.eval`.

These forward results are now complemented by complete finite-trace decomposition for the FIRST-to-SECOND boundary:
`SequentialLinkedRun` records ordinary first-component steps, each full transfer round, the zero-exit boundary and any finite second-component suffix. `SequentialLinkedRun.sound` constructs a linked `Steps` trace from that certificate. Conversely, `steps_compose_decompose` recovers the certificate from every finite linked trace whose start is in FIRST and endpoint is in SECOND. The theorem includes active second endpoints. `steps_second_preserves_first` proves that the second suffix cannot alter the preserved first register store. Reverse decomposition of every finite prefix is now provided by `SequentialLinkedPrefix` and `steps_compose_prefix_decompose`, including prefixes ending in FIRST or TRANSFER. For an individual `CounterMachine`, `CounterBigStep.lean` now proves the big-step/Part/divergence equivalence. Lifting that equivalence to the `StructuredProgram` AST remains open until its compiler is verified.

## Phase-complete prefix decomposition

`SequentialLinkedPrefix` is a data certificate with endpoints in any of the three linker phases. `stopFirst` represents a zero-step FIRST endpoint; `firstStep` appends an ordinary first-component step; `stopTransfer` records the decrement into TRANSFER before the matching increment; `transferRound` records both transfer steps; and `enterSecond` records the zero-exit plus any finite SECOND suffix. `SequentialLinkedPrefix.sound` provides forward trace construction, while `steps_from_second_decompose` and `steps_compose_prefix_decompose` recover the certificate from any finite linked prefix starting in FIRST. Thus prefixes ending in FIRST, TRANSFER or SECOND are covered, including an active SECOND endpoint. Only lifting the unbounded partiality/divergence equivalence from an individual CounterMachine to the StructuredProgram AST remains open.

## Exact transition accounting

The decomposition certificate is an inductive `Type` value so its constructors can be inspected to compute exact counts. It exposes `firstStepCount`, `transferRoundCount`, `secondStepCount` and `firstHaltValue`. Theorems `final_result_zero` and `transferRoundCount_eq_firstHaltValue` prove exhaustion of the source register and the exact number of transfer rounds. `fuel_decomposition_using_firstHaltValue` establishes:

\\[
T = T_{first} + (2n+1) + T_{second}.
\\]

The active-second example has `T_first=1`, `n=2`, `T_second=0` and total budget `6`.

## Lean regression example

`AINew/Tests/CounterCompositionLoop.lean` includes a concrete end-to-end
example:

- first component executes `Emit` once and halts with value 2 in its result
  register;
- linker transfers the value in exactly five transitions;
- second component increments its own register and halts;
- the complete exact budget is \(1+5+1=7\);
- final output remains 1, demonstrating that the first component's `Emit`
  effect is preserved through linking.

A second example ends the second trace at an active instruction and checks
that the exact budget returns `fuelExhausted`. A third uses
`runUntilHalt_compose_mem` to establish membership in the unbounded partial
output.

## Python regression

The existing test
`scripts/tests/test_counter_composition_oracle.py::test_composed_register_identity_then_double`
now splits each of the 257 input runs at the first fragment's exact boundary
\(2n+1\). It checks that:
- the prefix is at the first fragment's halt label with result register \(n\);
- the suffix, started from that exact intermediate state with the remaining
  budget, yields exactly the same final configuration as the unsplit run.

The composition-oracle module now contains ten methods and the full repository inventory contains 76 methods. Two reverse-simulation tests were added in this checkpoint; the changed remote unittest source and full suite have not yet been run as a complete checkout in this session.

## Verification boundary

The Lean modules are source additions connected to the default
`AINew.lean` target. Lean 4.33.0 elaboration, `lake build` and kernel replay
remain **NOT RUN** because the pinned toolchain is unavailable in the current
execution environment. Do not treat source-level presence as PROOF-PASS.

Still open:
- a compiler from each `StructuredProgram` constructor to these linked
  machine fragments, with big-step/Part/divergence preservation and reflection.
