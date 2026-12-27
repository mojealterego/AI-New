# Big-step termination and operational divergence

## Scope

This checkpoint formalizes finite terminating executions of one
`CounterMachine`, relates them to both bounded execution and the existing
`Part Nat` evaluator, and proves the corresponding nontermination result.

It is deliberately machine-level. The structural-program AST does not yet
have a verified compiler into counter machines, so this file does not claim
an end-to-end AST-to-machine divergence theorem.

## Big-step relation

`AINew/Machine/CounterBigStep.lean` introduces:

- `BigStep machine initial output`: there is a finite sequence of machine
  transitions ending at a halt instruction, and the final output counter is
  exactly `output`;
- `BigStep.halt`: a configuration whose current instruction is halt;
- `BigStep.step`: one real machine transition followed by a big-step
  derivation from its successor.

No fuel parameter appears in the relation. It expresses finite termination
structurally rather than as an implementation detail of the evaluator.

## Bounded/unbounded correspondence

The module proves both directions:

- `BigStep.to_runFuel`: every big-step derivation has a finite fuel budget
  and final configuration for which `runFuel` returns `halted`;
- `runFuel_halted_to_BigStep`: every bounded run returning `halted`
  induces a big-step derivation;
- `BigStep.iff_exists_runFuel`: exact equivalence between big-step
  termination and some bounded run returning `halted`;
- `runUntilHalt_mem_iff_BigStep`: an output belongs to the existing
  `StateTransition.eval`-backed `Part Nat` evaluator exactly when that
  output has a big-step derivation.

Thus the three terminating views agree:

\[
\text{BigStep}(M,c,n)
\iff
\exists k,c'.\; \operatorname{runFuel}(M,k,c)
  = \operatorname{halted}(c') \land c'.output=n
\iff
n \in \operatorname{runUntilHalt}(M,c).
\]

## Determinism

`BigStep.deterministic` proves that one initial configuration cannot
produce two different big-step outputs.

The proof uses:
- the fact that `step = none` exactly at halt instructions;
- determinism of the single-step transition;
- induction over the first finite derivation.

## Divergence

`Diverges machine initial` means that for every finite fuel budget there is
a current configuration at which `runFuel` returns `fuelExhausted`.

The module strengthens this with `Diverges.active_frontier`: every such
frontier has a non-halt instruction. A nonterminal stuck state is excluded by
the machine contract `step = none ↔ instruction = halt`.

The principal equivalences are:

- `no_BigStep_iff_Diverges`: there is no finite big-step result exactly
  when every finite fuel budget is exhausted;
- `runUntilHalt_no_output_iff_Diverges`: the unbounded partial output has
  no member exactly when the machine diverges.

Consequently, for the counter-machine operational semantics, termination and
divergence are preserved and reflected across the big-step, bounded-run and
partial-output views. This is stronger than treating one fuel-exhausted run
as evidence of divergence: the theorem requires exhaustion for every finite
budget.

## Lean regression programs

`AINew/Tests/CounterBigStep.lean` is imported by the default `AINew.lean`
target. It contains:

1. an immediate-halt machine with a nonzero initial output;
2. an Emit-then-halt machine, proving an output membership result;
3. a self-incrementing machine with an explicit formula for its configuration
   after every finite number of steps;
4. a proof that this machine is `Diverges`;
5. a proof that its `Part` output has no member;
6. a proof that every finite frontier remains at a non-halt instruction;
7. a proof that no big-step result can exist for the diverging machine;
8. use of the two-way big-step/bounded-run correspondence.

## Register-valued result semantics

`CounterBigStep.lean` additionally defines `RegisterBigStep machine resultCounter initial value` and `runUntilHaltRegister`. This is the compiler-facing semantic contract: the mathematical output is read from a designated counter, while the global `Configuration.output` continues to record `Emit` effects separately. `RegisterBigStep.to_steps` extracts a finite exact trace; `RegisterBigStep.output_shift` shows that adding an initial Emit offset does not change the designated register result; `runUntilHaltRegister_mem_iff_RegisterBigStep` connects register-valued big-step to `Part` membership.

## Remaining work

- A compiler from every `StructuredProgram` constructor to counter-machine
  fragments.
- A semantic-preservation theorem for that compiler in both directions.
- Lifting the big-step/Part/divergence equivalence from individual counter
  machines to the structural-program AST.
- Lean 4.33.0 elaboration, `lake build` and kernel replay.

The module is committed and imported, but Lean compilation and kernel
checking remain **NOT RUN** in the current environment. All new declarations
are SOURCE-READY, not PROOF-PASS.
