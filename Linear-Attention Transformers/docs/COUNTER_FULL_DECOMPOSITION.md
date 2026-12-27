# Full finite-trace decomposition across the sequential linker

## Scope and exact theorem boundary

The Lean formalization now covers every finite linked prefix that starts in the first component namespace, regardless of its endpoint phase: FIRST, TRANSFER or SECOND. The endpoint in SECOND may be active or halted. The start and final label of the second machine do not need to be `halt`.

## Lean decomposition grammar

`AINew/Machine/CounterCompositionLoop.lean` introduces the inductive
certificate `SequentialLinkedRun`. Its three constructors correspond to
the only ways to progress from the first component towards the second:

1. **`firstStep`** — one ordinary non-halt instruction of the first
   component, followed by another decomposition.
2. **`transferRound`** — the first component is at a halt label with a
   positive result counter. The linked machine executes exactly two
   transitions: decrement the first result counter, then increment the
   second input counter and return to the same first halt label. The
   certificate continues from those updated stores.
3. **`enterSecond`** — the first result counter is zero at the halt label.
   One zero-branch transition enters `second.start`, followed by any finite
   `Steps` trace of the second component. The suffix may end at an active
   instruction, not only at `halt`.

The certificate records the final first-counter store separately from the
second component's final configuration. It is an inductive `Type` certificate, not a `Prop`: its constructors are inspected to compute exact component and transfer counts. The proof fields stored inside each constructor remain propositions and do not add runtime state.

### Soundness

`SequentialLinkedRun.sound` converts any certificate into an exact
`Steps` trace of the linked machine. The resulting transition count is
exactly the sum of:
- ordinary first-component transitions;
- two transitions for each complete transfer round;
- one zero-exit transition;
- all supplied second-component transitions.

### Completeness for traces that cross into the second namespace

`steps_compose_decompose` proves the converse for any exact linked
`Steps` trace whose start is `embedFirstConfiguration` and whose endpoint
is `embedSecondConfiguration`.

Its proof:
- inspects every first-namespace instruction;
- recovers ordinary component transitions with
  `step_first_fragment`;
- distinguishes the zero branch from the positive transfer branch at every
  first-component halt;
- inverts each transfer-controller step with `step_transfer`;
- recurses after each complete decrement/increment pair;
- uses `steps_second_preserves_first` to show that second-component
  execution cannot alter the first register store;
- recovers the original second-component suffix with
  `steps_second_fragment_iff`.

This is a full finite-trace decomposition for the stated first-to-second
boundary condition, including an active second-component endpoint. It is
stronger than the earlier reverse theorem restricted to terminal second
starts.


### Computed invariants and exact fuel formula

The certificate has total, structurally recursive projections:
- `firstStepCount`: ordinary steps in the first component;
- `transferRoundCount`: completed two-transition decrement/increment rounds;
- `secondStepCount`: steps in the second component after the zero-exit boundary;
- `firstHaltValue`: value in the designated first result register at the first halt boundary.

The formal invariants are:
- `SequentialLinkedRun.final_result_zero`: the designated first result register is zero after a complete transfer/decomposition;
- `SequentialLinkedRun.transferRoundCount_eq_firstHaltValue`: the number of completed transfer rounds equals the value at the first halt boundary;
- `SequentialLinkedRun.fuel_decomposition`: exact total fuel is `firstStepCount + (2*transferRoundCount + 1 + secondStepCount)`;
- `SequentialLinkedRun.fuel_decomposition_using_firstHaltValue`: substitutes the original result value directly into the total-length formula.

Thus for an original result value \\(n\\):

\\[
T = T_{first} + (2n+1) + T_{second}.
\\]

The active-second regression decomposes six transitions as `1 + (2*2 + 1 + 0)`: one `Emit` in FIRST, two transfer rounds, the zero-exit boundary and zero steps in the active SECOND suffix.

## Concrete Lean regression

`AINew/Tests/CounterCompositionLoop.lean` adds a second-component-active
example:
- first component executes one `Emit` and reaches its halt label;
- source register contains two;
- two complete transfer rounds move the value into the second input;
- the zero branch enters an active second component;
- the exact prefix has six transitions and the linked run returns
  `FUEL_EXHAUSTED` at the second component's start.

The example also applies `steps_compose_decompose` to recover the
`SequentialLinkedRun` certificate from the linked `Steps` trace.

Additional Lean examples recover a prefix ending in TRANSFER after the source decrement but before the matching increment, and a zero-step prefix ending in FIRST.

## Phase-complete prefix grammar

`SequentialLinkedPrefix` is an inductive data certificate with five constructors:

1. `stopFirst` — zero transitions, retaining the current FIRST configuration;
2. `firstStep` — one ordinary non-halt instruction of the first component and a recursive suffix;
3. `stopTransfer` — exactly one transition from a positive first halt into the TRANSFER controller, before its increment/return step;
4. `transferRound` — a full two-transition decrement/increment round and a recursive suffix;
5. `enterSecond` — the zero-exit boundary plus any finite `Steps` suffix in SECOND, including zero steps or an active endpoint.

`SequentialLinkedPrefix.sound` maps each certificate to the exact linked `Steps` trace. `steps_from_second_decompose` first recovers the original second-component trace from any suffix beginning in SECOND. Then `steps_compose_prefix_decompose` proves the converse for every finite linked trace beginning in FIRST. It distinguishes incomplete transfer from a complete round and does not lose a transition at any phase boundary.

The narrower theorem `steps_compose_decompose` remains useful for complete FIRST-to-SECOND executions; it is a specialization of the phase-complete result's intended scope and retains explicit component trace accounting.

## Python trace decomposer

`scripts/counter_composition_oracle.py` adds:

- `TransferCycle`: the halt configuration, intermediate transfer
  configuration, returned first configuration and source value before the
  decrement;
- `LinkedTraceDecomposition`: component traces, completed transfer cycles,
  an optional incomplete transfer, final status, and explicit transition
  accounting;
- `decompose_linked_execution`: executes a bounded run beginning in
  `FIRST` and records its phase-aware decomposition.

The decomposer also represents partial runs:
- before the first component reaches its halt;
- after the first decrement has entered `TRANSFER` but before the matching
  increment/return;
- after entry into the second component, including an active second state.

It validates the accounting identity:

\[
T = T_{first} + 2N_{transfer} + T_{partial-transfer}
    + T_{boundary} + T_{second}.
\]

Here `T_partial-transfer` is either zero or one, and `T_boundary` is
either zero or one.

## Regression coverage

The composition oracle module contains ten test methods. The two new
decomposition tests check:
- complete identity-to-double runs for inputs 0–16, both stopped exactly at
  the active second entry and after the full second execution;
- all transfer values in descending order, correct phase alternation and
  exact transition accounting;
- partial first-component runs and partial transfer states for inputs 1–16.

The repository-wide Python test inventory contains **76 methods in eight
files**. The two new tests have been added to the remote source but have not
yet been run in a complete checkout. No PASS result is claimed.

## Still open

- Two-way equivalence of unbounded partial results, including divergence
  preservation and reflection.
- Compilation of all `StructuredProgram` constructors into linked counter
  machines, with an end-to-end semantic correctness theorem.

## Verification boundary

The Lean additions are source-level and wired through the default
`AINew.lean` target. Lean 4.33.0 elaboration, `lake build` and kernel replay
remain **NOT RUN** because the pinned toolchain is unavailable in the current
execution environment. The full 76-method Python suite is also **NOT RUN**.
