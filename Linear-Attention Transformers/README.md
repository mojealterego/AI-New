# Linear-Attention Transformers (AI-New)

**Project location:** `Linear-Attention Transformers/`. All code, Lean/Lake configuration, tests, documentation and roadmap for this project live inside this directory. Run the commands below from the project directory; from the repository root, first run `cd "Linear-Attention Transformers"`.

AI-New is a research and engineering project for a formally specified, auditable computation substrate based on linear-attention transformers.

The initial technical basis is Shaotong Sun, Linear-Attention Transformers Are Turing Complete: A Machine-Checked Proof in Lean 4, arXiv:2612.39772v1 (22 December 2026). The paper proves that three exact-rational, one-layer linear-attention constructions can simulate counter machines one generated token per step:

- Route A: vanilla additive linear attention.
- Route B: the delta rule, with the decay gate fixed to 1.
- Route C: normalized linear attention.

The proof also formalizes Minsky's universality theorem and derives undecidability of halting for the constructed models.

## Critical distinction

The theorem is about expressive capacity under idealized assumptions, not a claim that ordinary trained LLMs are universal computers in deployment. The construction assumes exact rational arithmetic, unbounded generation, greedy decoding, hand-designed weights and machine-specific vocabulary. With fixed precision and fixed-size state, the model has finitely many reachable states and therefore cannot be Turing complete.

AI-New keeps the formal result separate from practical execution. Any finite-precision runtime, approximate arithmetic, learned model, hardware backend or performance claim must be evaluated independently and must not inherit the theorem's guarantees by implication.

## Project structure

- AINew/Model/ — exact-rational attention updates, rational gates, one-layer transformer and greedy decoder.
- AINew/Machine/ — counter-machine semantics, operation tokens, bounded execution, structural partial-recursive programs and disjoint counter-fragment relocation.
- AINew/Tests/CounterMachine.lean — Lean regression programs for identity, double, addition and exact fuel boundaries (included in the default target; awaiting Lean build).
- AINew/Machine/StructuredProgram.lean and AINew/Tests/StructuredProgram.lean — partial-recursive AST, Part-valued denotation and Mathlib Nat.Partrec certificate (SOURCE-READY; awaiting Lean build).
- AINew/Machine/CounterRelocation.lean and AINew/Tests/CounterRelocation.lean — disjoint namespace embedding with one-step and bounded-run preservation theorems (SOURCE-READY; awaiting Lean build).
- AINew/Machine/CounterComposition.lean and AINew/Tests/CounterComposition.lean — sequential linking of two fragments and register-transfer step contracts (SOURCE-READY; full run-composition proof pending).
- AINew/Machine/CounterBigStep.lean and AINew/Tests/CounterBigStep.lean — finite big-step termination, exact correspondence with bounded runFuel and Part membership, deterministic outputs, and the equivalence between no finite result and operational divergence (SOURCE-READY; Lean 4.33.0 kernel-check pending).
- AINew/Machine/CounterCompilation.lean and AINew/Tests/CounterCompilation.lean — explicit input/result-register ABI, Zero and Successor lowering, recursive Composition through the linked-machine transfer loop, and exact bidirectional `Part`-membership equivalence for the accepted total AST subset. Projections, Pair, primitive recursion and μ-search fail closed with `none` (SOURCE-READY; Lean 4.33.0 kernel-check pending).
- AINew/Machine/CounterCopy.lean and AINew/Tests/CounterCopy.lean — exact 3-register copy macro preserving source, adding to destination, clearing scratch and preserving Emit history; full cost `5*n+2` and one-short boundary theorem (SOURCE-READY; Lean 4.33.0 kernel-check pending).
- AINew/Machine/CounterArithmetic.lean and AINew/Tests/CounterArithmetic.lean — 4-register multiplication macro preserving multiplicand, consuming multiplier, adding the product to an accumulator and clearing scratch; exact cost `b*(5*a+3)+1`, one-short frontier and register-valued Part theorem (SOURCE-READY; Lean 4.33.0 kernel-check pending).
- AINew/Machine/CounterCompare.lean and AINew/Tests/CounterCompare.lean — source-preserving 6-register comparator with LT/EQ/GT result code, scratch restoration, exact piecewise fuel theorem and register-valued Part result (SOURCE-READY; Lean 4.33.0 kernel-check pending).
- AINew/Machine/CounterSubtract.lean and AINew/Tests/CounterSubtract.lean — saturating subtraction `max(left-right,0)` with exact piecewise fuel and register-valued Part result; inputs are consumed (SOURCE-READY; Lean 4.33.0 kernel-check pending).
- AINew/Machine/CounterMinMax.lean and AINew/Tests/CounterMinMax.lean — simultaneous min/max in one destructive traversal, additive result accumulators and exact cost `2*(left+right)+2` (SOURCE-READY; Lean 4.33.0 kernel-check pending).
- Detailed specification and remaining compiler obligations: `docs/COUNTER_COPY_MACRO.md` and `docs/COUNTER_COMPILATION.md`. Comparator contract: `docs/COUNTER_COMPARE_MACRO.md`.
- AINew/Machine/CounterCompositionLoop.lean and AINew/Tests/CounterCompositionLoop.lean — indexed exact transition traces, the `2*n+1` handoff theorem, exact/one-short `runFuel` status and register-preservation contracts (SOURCE-READY; awaiting Lean build). The module also contains reverse equivalences for first-namespace-only and second-namespace traces, inverse transfer/boundary classifiers, deterministic terminal-trace uniqueness and a restricted reverse transfer theorem. It now also defines `SequentialLinkedRun`, `SequentialLinkedRun.sound` and `steps_compose_decompose`, which decompose every finite linked trace from a first-namespace start to a second-namespace endpoint, including an active second endpoint (SOURCE-READY; awaiting Lean build). `SequentialLinkedPrefix`, `SequentialLinkedPrefix.sound` and `steps_compose_prefix_decompose` extend reverse decomposition to every finite prefix from FIRST, including endpoints in FIRST and partial TRANSFER. The certificate is an inductive `Type` value with computable `firstStepCount`, `transferRoundCount`, `secondStepCount` and `firstHaltValue` projections; `fuel_decomposition_using_firstHaltValue` gives the exact `T_first + (2*n+1) + T_second` budget formula. The module also contains the finite sequential-composition theorem for first trace + handoff + second trace, exact HALTED/FUEL_EXHAUSTED status and a `runUntilHalt` output-membership result. The linker initializes the second block's store to zero and loads the external input only into the selected first-block register.
- AINew/Simulation/RouteA.lean — vanilla attention compiler and one-step counter-machine correspondence.
- AINew/Simulation/Interface.lean — route-independent SimRel/Simulates contract and unbounded run equivalence.
- AINew/Simulation/RouteAInvariant.lean — Route-A prompt invariant, complete simulation contract, run_eq and run_dom theorems.
- AINew/Simulation/RouteB.lean and RouteBInvariant.lean — two delta-rule heads, their memory invariant and complete simulation contract.
- AINew/Tests/ — compile-time Lean examples and Route-A/Route-B/decoder regression checks.
- docs/PAPER_ANALYSIS.md — source-derived requirements and limitations.
- docs/ARCHITECTURE.md — module boundaries and invariants.
- docs/ROADMAP.md — sequential delivery gates and acceptance criteria.
- docs/UPSTREAM_PROVENANCE.md — paper and reference implementation provenance.
- docs/VERIFICATION_STATUS.md — current verification evidence and known blockers.
docs/LEAN_4_33_PARSER_AUDIT.md — grammar evidence and limits of the Lean 4.33.0 lexical audit.
docs/ROUTE_SIMULATION.md — scope, reproducibility commands and interpretation of the independent finite-state simulator.
docs/COUNTER_MACHINE_ORACLE.md — independent counter-machine transition, token and fuel oracle.
docs/STRUCTURED_PROGRAMS.md — AST constructors, partial denotation, μ-search semantics and current compiler gaps.
docs/COUNTER_RELOCATION.md — disjoint counter/label namespace embedding, exact simulation contracts and test evidence.
docs/COUNTER_COMPOSITION.md — two-fragment linker, transfer protocol, output contract and outstanding proof obligations.
docs/COUNTER_COMPOSITION_LOOP.md — exact transfer-loop trace, `2*n+1` and one-short fuel semantics, register invariants and test evidence.
docs/COUNTER_SEQUENTIAL_COMPOSITION.md — finite trace concatenation, exact combined run budget, output accumulation and current partiality/divergence proof gaps.
docs/COUNTER_REVERSE_SIMULATION.md — reverse component-step/trace simulation, phase restrictions, terminal transfer uniqueness and remaining full-decomposition obligations.
docs/COUNTER_FULL_DECOMPOSITION.md — phase-aware grammar, complete first-to-second finite trace decomposition, partial-prefix Python model and proof boundary.

The current implementation is an independently authored foundation. It does not vendor code from the reference repository.

## Toolchain

- Lean 4: leanprover/lean4:v4.33.0
- Mathlib source revision: db584cd6d46c92f209a44c0f1c829460d327499d
- Dependency policy: pin exact revisions; no floating versions.

After installing elan with the pinned Lean toolchain, build locally with:

    lake exe cache get
    lake build

The repository contains `scripts/audit_lean.py` for static proof-source hygiene (including executable interpolation expressions in prefix and built-in parser contexts), parsed TOML validation of the single approved Mathlib dependency (no extra Lake `require` entries) and import-closure checks. Run it with `python3 scripts/audit_lean.py` (Python 3.11+). The `scripts/verify.sh` entry point discovers and runs all 108 current unit and mocked integration test methods, executes the static audit, enforces Lean 4.33.0, retrieves the pinned Mathlib cache and then executes `lake build`. Invoke it with `sh scripts/verify.sh`. Set `VERIFY_LOG_FILE=artifacts/verify.log` to preserve the environment metadata and complete output in a log. The Git branch, HEAD and initial working-tree state are captured before that log is created.

## Verification status

Reproduce the complete Python suite from this project directory with:

    python3 -m unittest discover -s scripts/tests -p "test_*.py" -v

The verification script additionally requires the pinned Lean/Lake toolchain:

    sh scripts/verify.sh


The repository also includes `scripts/counter_composition_oracle.py`, a bounded simulator for sequentially linking two register-based counter-machine fragments. It tests transfer loops and an identity-then-double composition. See `docs/COUNTER_COMPOSITION.md`; it is not a Lean kernel check.

The repository also includes `scripts/counter_relocation_oracle.py`, a bounded oracle for embedding a counter machine into a disjoint namespace. It checks reserved label/counter slots, step commutation and bounded-run commutation across small generated machines. See `docs/COUNTER_RELOCATION.md`; this is not a Lean kernel check.

The repository also includes `scripts/structured_program_oracle.py`, a bounded independent oracle for zero, successor, projections, pairing, composition, primitive recursion and mu-search. Its 8 tests pass normally and under `python -O`; `SEARCH_LIMIT` is explicitly not treated as divergence. See `docs/STRUCTURED_PROGRAMS.md`. This oracle is not a Lean kernel check and does not compile programs to counter machines.

The repository also includes `scripts/counter_machine_oracle.py`, an independent executable model of the counter-machine and token contracts, including `HALTED` versus `FUEL_EXHAUSTED`. Run `python3 scripts/counter_machine_oracle.py --max-input 16` and `python3 -m unittest scripts.tests.test_counter_machine_oracle -v`. It covers identity and double for inputs 0–16, addition for every pair in 0–16, and the token/step relation on a finite exhaustive machine space. It is not a Lean kernel check.

The repository also includes `scripts/math_property_oracle.py`, an exact-Fraction evaluator for the linear-attention core. Its dimension sweep covers key and value dimensions 1–8, 64 deterministic generated cases and 768 exact algebraic identities. Reproduce it with `python3 scripts/math_property_oracle.py`; run its unit tests with `python3 -m unittest scripts.tests.test_math_property_oracle -v`. This is independent executable evidence, not Lean elaboration or a kernel check.

The repository also includes `scripts/route_simulation.py`, an independent finite-state oracle for Route A/Route B scoring, counter transitions, prompt tokens and delta-memory invariants. Run it with `python3 scripts/route_simulation.py`. It validates malformed instruction encodings, tokens and counter configurations before simulation. Its finite scope and limits are documented in `docs/ROUTE_SIMULATION.md`; it complements (but does not replace) the formal Lean proofs. The current execution host has no Lean/Lake installation and cannot resolve github.com from its shell, so a clean build has not been run. Static inspection is not a passing proof/build. See docs/VERIFICATION_STATUS.md for the P0 environment probe and exact status.

## Source

- Paper: https://arxiv.org/abs/2612.39772
- Referenced Lean project: https://github.com/sauceeeeage/linearTransformer_turingCompleteness
- Reference commit cited with the paper: 59270549521095d01fa71e21f858f9300bc19fa6

The arXiv paper is marked CC BY 4.0; AI-New attributes the paper and records the license in docs/UPSTREAM_PROVENANCE.md. The separate GitHub repository containing the Lean source has no detected LICENSE file. AI-New therefore does not vendor or copy that repository's source.

## Working rules

1. Preserve the paper's definitions and distinguish proved results from engineering extensions.
2. Keep the three attention routes separate until their invariants and costs are independently established.
3. No sorry, project-added axioms, unsafe shortcuts or unbounded recursion in proof-critical code.
4. Every theorem claim must be checked by Lean's kernel.
5. Every roadmap gate requires executable evidence; incomplete work remains explicitly incomplete.
6. Do not claim deployed-model Turing completeness under finite precision.

- `AINew/Machine/CounterSquare.lean` — source-preserving Square contract and copy→multiply budget.
- `AINew/Machine/CantorPairing.lean` — explicit Mathlib `Nat.pair` branch contract.
