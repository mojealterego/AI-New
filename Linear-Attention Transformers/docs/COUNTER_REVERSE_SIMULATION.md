# Reverse simulation for sequential counter-machine linking

## Scope

This checkpoint adds reverse simulation for component traces that remain
inside one tagged namespace, plus inverse classification for individual
boundary and transfer transitions. It does **not** yet decompose every
arbitrary linked trace from its first start state into three components.

The distinction matters because a path may visit a `first` label, pass
through a transfer controller, and return to the same `first` halt label.
Endpoint labels alone are insufficient to identify a pure first-component
trace.

## Lean contracts

`AINew/Machine/CounterCompositionLoop.lean` now contains:

- `step_first_fragment_inv`: if a transition starts in the first namespace,
  its original instruction is non-halt, and its successor remains in the
  first namespace, then the transition is exactly an original first-machine
  step.
- `FirstNamespaceTrace`: an inductive trace relation that requires every
  linked step to remain in the first namespace.
- `firstNamespaceTrace_iff_steps`: exact equivalence between
  `FirstNamespaceTrace` and the original first-machine `Steps` relation.
- `step_second_fragment_inv`: inverts any linked step from the second
  namespace and recovers the unique original second-machine successor.
- `steps_second_fragment_iff`: exact equivalence between a second-machine
  trace and its embedding in the linked machine.
- `step_transfer_inv`: reconstructs the unique transfer-controller
  successor, including the incremented second input register and return
  label.
- `step_first_halt_inv`: inverts the first halt rewrite and distinguishes
  the zero exit into the second fragment from the positive-result transfer
  branch.
- `Steps.deterministic`: two traces of equal length from the same
  configuration have the same endpoint.
- `Steps.final_unique`: two finite traces of a deterministic machine that
  end at halted states have the same final configuration.
- `Steps.length_unique_of_halted_final`: two finite traces from the same
  initial state to the same halted state have equal lengths.
- `transfer_loop_terminal_trace_unique`: if the second machine's start
  instruction is halt, any finite linked trace from the first halt boundary
  to a terminal state must have exactly `2*n+1` transitions and the
  canonical post-transfer configuration.
- `SequentialLinkedRun`: an inductive grammar for ordinary first steps, complete transfer rounds and the entry into the second component with an arbitrary finite suffix;
- `SequentialLinkedRun.sound`: every grammar certificate produces an exact linked-machine trace;
- `steps_compose_decompose`: every finite trace from an embedded first state to an embedded second state has such a decomposition, even when the second endpoint is active;
- `steps_second_preserves_first`: the second suffix preserves the first namespace's counters.
- `SequentialLinkedPrefix`: a phase-complete data grammar for zero-step FIRST endpoints, ordinary FIRST steps, partial TRANSFER endpoints, complete transfer rounds and any finite SECOND suffix;
- `SequentialLinkedPrefix.sound`: prefix certificate soundness;
- `steps_from_second_decompose`: inverse extraction of an original second-machine suffix from an arbitrary linked endpoint;
- `steps_compose_prefix_decompose`: reverse decomposition for every finite linked prefix from FIRST, irrespective of its endpoint phase.

The new declarations contain no `sorry`, `admit`, `axiom` or `unsafe`
constructs. They are source-level additions only until Lean 4.33.0
elaboration and kernel replay have run.

## Independent Python oracle

`scripts/counter_composition_oracle.py` now provides:

- `reverse_first_step`;
- `reverse_second_step`;
- `reverse_transfer_step`;
- `classify_first_halt_boundary`;
- `BoundaryKind.ZERO_EXIT` and `BoundaryKind.TRANSFER`.

The test module adds two regression methods:

1. Exhaustive reverse classification across all 162 two-label, one-counter
   machines, both labels, three counter values and two output values.
2. Transfer-step inversion across every return label, six source values and
   four target values, including rejection of a mutated successor.

There are now ten composition-oracle test methods and 76 test methods in
the repository's current Python test inventory. The new remote tests have
not yet been executed as a full checkout, so no PASS result is claimed.

## Precisely what remains open

- A phase-aware reverse decomposition theorem for every finite prefix
  beginning in FIRST is now provided by `SequentialLinkedPrefix.sound` and
  `steps_compose_prefix_decompose`. The endpoint may remain in FIRST, stop
  midway through TRANSFER, or be in SECOND (active or halted).
- Reverse transfer characterization when the second machine's start
  instruction is nonterminal. In that case the linked run may continue after
  entry into the second component, so terminal-state uniqueness alone is
  insufficient.
- A full two-way equivalence of unbounded partial results, including
  divergence preservation and reflection.
- Compilation of every `StructuredProgram` constructor into the linked
  counter-machine representation.

The phase-complete prefix theorem now also classifies prefixes that stop in FIRST or TRANSFER. Two-way equivalence of unbounded partial results and divergence preservation/reflection remain open.

## Verification boundary

The Lean modules are wired into the project's default `AINew.lean` target.
Lean 4.33.0 elaboration, `lake build` and kernel replay remain **NOT RUN**
because the pinned toolchain is unavailable in the current environment.
The complete 76-method Python suite is also **NOT RUN**.
