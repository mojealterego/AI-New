# Sequential counter-machine composition

## Interface

The linker takes two deterministic counter machines and two register selectors:

- `firstResult`: register in the first machine containing the value to pass;
- `secondInput`: register in the second machine that receives the value.

Their counter stores are kept disjoint through `Sum FirstCounter SecondCounter`.
Labels are kept disjoint through `CompositionLabel` constructors:

- `first label` for the first block;
- `second label` for the second block;
- `transfer returnLabel` for the linker controller.

No numeric label remapping or shared counter numbering is assumed. `initialCompositionConfiguration` loads the external input into only the selected first-block register and initializes every second-block register to zero.

## Transfer protocol

At each halt label of the first fragment, the linker substitutes a
zero/decrement instruction on `firstResult`:

- if the register is zero, jump to the second fragment's start;
- if it is positive, decrement it and enter `transfer returnLabel`.

The transfer controller increments `secondInput` and jumps back to the
original first halt label. This repeats until the first result register is
zero. Existing content in the second input register is preserved and the
first result is added to it.

For a value \(n\), the handoff takes exactly \(2n+1\) transitions:
\(n\) decrement/transfer pairs, followed by one final zero branch.
The transfer does not change the global output count.

The output field is shared and additive across both fragments. Therefore the
linker is appropriate for the structural-program compiler, where values are
kept in designated counter registers. A component that uses `Emit` has
observable output effects that accumulate across composition; this is not
silently reset by the linker.

## Lean contracts

`AINew/Machine/CounterComposition.lean` defines:

- `CompositionLabel` and `linkedConfiguration`;
- `composeMachine`, which remaps every first/second instruction into its
  disjoint tagged namespace and inserts the transfer controller;
- `step_first_fragment`, proving every non-halt instruction in the first block preserves the original one-step semantics;
- `step_second_fragment`, proving every instruction (including halt) in the second block preserves the original one-step semantics;
- `step_first_halt_zero`, proving the zero-result branch enters the second block without changing either store;
- `step_first_halt_positive`, proving one decrement and entry into the
  transfer controller;
- `step_transfer`, proving one increment of the second input register and
  return to the first halt test;
- `linked_first_counter` and `linked_second_counter`, preserving the two
  independent counter stores.

The module is imported into the default `AINew` target. Concrete examples are
in `AINew/Tests/CounterComposition.lean`.

These local contracts are now complemented by the finite-trace composition theorem in `AINew/Machine/CounterCompositionLoop.lean`. Given an exact finite trace for each component and the explicit post-transfer interface, `compose_steps_of_sequential_steps` constructs the complete linked trace; `runFuel_compose_halted`, `runFuel_compose_exhausted` and `runUntilHalt_compose_mem` establish the resulting bounded status and forward partial-output membership. The reverse decomposition of arbitrary linked runs and equivalence of divergence remain open. See `docs/COUNTER_SEQUENTIAL_COMPOSITION.md`.

## Independent finite-state oracle

`scripts/counter_composition_oracle.py` and
`scripts/tests/test_counter_composition_oracle.py` provide an independent
finite-state model of the linker.

Six tests cover:

1. Disjoint component label/counter namespaces and initialization.
2. Transfer for source values 0–12 and pre-existing target values 0–4.
3. Full composition of a register-identity machine followed by a
   register-double machine, for inputs 0–256 (257 cases).
4. Exact versus one-short transfer budgets for 257 source values and three target seeds (771 pairs of runs).
5. Additive `Emit` effects across both component fragments.
6. Invalid register selectors and fuel values.

The exact transfer boundary is `2*n+1`; its one-short prefix is `2*n`. The current harness validates 771 exact/one-short pairs.

For the identity-then-double machine, the exact full-run budget is
(9n+4): (2n+1) for the first block, (2n+1) for handoff, and
(5n+2) for the second block. The test checks exact fuel halts and a budget
one transition shorter remains fuel-exhausted.

Execution evidence: an isolated local Python 3.13 reference-model harness passed
**6/6 tests**. The complete remote unittest module and `py_compile` were not
run as a full checkout in this session. The regression covers **257/257**
inputs (0–256), including exact fuel and one-step-short fuel. This is not a
Lean elaboration or kernel-check result.

## Remaining work

- Elaborate and kernel-check the exact handoff-loop proofs under Lean 4.33.0.
- Prove the sequential run-composition theorem, including partiality and
  exact output behavior.
- Add a compiler from structural `pair`, `compose`, primitive recursion
  and `mu` into linked counter-machine fragments.
- Elaborate the new Lean modules under the pinned Lean 4.33.0 and complete
  kernel-check after the environment blocker is resolved.
