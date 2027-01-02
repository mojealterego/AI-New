# Verification status

Date: 27 December 2026

## Repository state

- Repository: mojealterego/AI-New
- Branch: main
- Default branch confirmed through GitHub repository metadata.
- All initial project files are present in the remote main tree and were re-read after creation.
- Reference paper: arXiv:2612.39772v1.
- Lean toolchain pinned: leanprover/lean4:v4.33.0.
- Mathlib pinned to commit: db584cd6d46c92f209a44c0f1c829460d327499d.

## Checks performed in this work session

| Check | Result | Evidence |
|---|---|---|
| Target repository identity and default branch | PASS | GitHub repository metadata |
| Initial target repository empty before bootstrap | PASS | GitHub contents/tree returned empty repository |
| Paper metadata and theorem targets inspected | PASS | Uploaded 39-page PDF and arXiv record |
| Reference formalization and cited commit identified | PASS | Upstream GitHub commit 59270549521095d01fa71e21f858f9300bc19fa6 |
| Mathlib dependency revision resolved | PASS | Upstream lake-manifest.json |
| Reference repository license file checked | PASS: no LICENSE file found | Recursive upstream tree |
| AI-New files written to main | PASS | GitHub create/update responses |
| AI-New remote tree re-fetched | PASS | GitHub recursive tree and file reads |

## Checks not performed

| Check | Status | Reason |
|---|---|---|
| Lean parser/elaborator | NOT RUN | Lean executable not installed in the active shell |
| Lake dependency resolution | NOT RUN | Lake executable not installed |
| Mathlib cache download | NOT RUN | Lake unavailable |
| lake build | NOT RUN | Lake unavailable |
| Lean examples across AINew/Tests | NOT RUN | They are compile-time Lean examples; no Lean runtime available |
| Static source hygiene audit | SOURCE-CHECK PASS | 16 Lean files scanned; no forbidden shortcuts found; scanner includes direct `sorryAx` detection; static only, not a kernel check |
| Kernel proof-dependency / axiom audit | NOT RUN | Requires compiled Lean artifacts and inspection of theorem dependencies |
| Runtime benchmarks | NOT RUN | Runtime is not yet implemented |
| Hugging Face Sandbox compilation attempt | BLOCKED | Sandbox creation returned HTTP 402: billing, payment method or PRO subscription required |
| Local network installation attempt | BLOCKED | DNS resolution for github.com failed; no network route to download elan/Lean |

No PASS claim is made for checks that were not executed. The next closure criterion is a clean build using the exact pinned toolchain and Mathlib revision.

## Additional source changes since the initial baseline

- Added `parallel_eq_recurrent` with supporting matrix-vector addition and outer-product read lemmas.
- Added delta-rule boundary lemmas for zero write strength and zero decay.
- Added the one-hot delta-rule column-overwrite theorem and concrete selected/unselected column examples.
- Added a one-write vanilla read decomposition and the exact normalized-attention denominator update.
- Added concrete normalizer and delta-rule checks to the Lean example suite.
- Added counter-machine determinism and halt/step correspondence theorems.
- Added fuel-boundary theorems distinguishing immediate halt from fuel exhaustion.
- Added concrete zero/decrement and emit examples.
- Added rational ReLU and clamp01 gates, including range lemmas.
- Added a one-layer transformer with three head modes, query/key/value/output projections, write-before-read attention, residual ReLU FFN, embedding and unembedding.
- Added feed_output_irrelevant and logits projection.
- Added a greedy decoder with first-in-order tie breaking, nonempty prompt ingestion, stop/output convention and fuel-bounded status.
- Added decoder tie-break and fallback examples.
- Added operation-token semantics, including legality of machine-generated decrements and halt-token characterization.
- Added Route-A residual coordinates, embedding, vanilla head, finite-sum decomposition and actual WQ/WK/WV projection laws.
- Added the exact one-hot RAM-slot update theorem and readout/test-counter correspondence.
- Added the ReLU zero-test, Route-A FFN shape and output projection laws.
- Added the Route-A one-layer compiler, Layer.forward correspondence, post-step residual representation and compiled-logit/score correspondence.
- Added the Route-A strict-winner theorem for compiled logits and regression examples for a one-counter double-output machine.
- Added a shared simulation contract (SimRel/Simulates) binding the actual recurrent transformer state to machine label, counters and output.
- Added a StateTransition.Respects proof connecting Route-A machine transitions and greedy decoder transitions.
- Added unbounded partial-run equality (run_eq) and halting-domain equivalence (run_dom) through Mathlib StateTransition.eval.
- Added a prompt invariant for BOS followed by n unary input tokens and instantiated the complete Route-A simulation contract.
- Added run_eq and run_dom regression examples for the Route-A double-output counter machine.
- These new Lean declarations and examples are present on `main`, but remain **UNVERIFIED** until a clean Lean build executes.

## Latest Route-A and shared-interface source additions

- Added `AINew/Simulation/Interface.lean`: a route-independent `SimRel` that binds the full recurrent transformer state to the machine label, counter store and output count.
- Added the `Simulates` contract with prompt initialization, legal feed preservation, strict greedy decision, halt-token correspondence and output-token correspondence.
- Added a one-step refinement theorem using `StateTransition.Respects`.
- Added partial-function equivalence `run_eq` and halting-domain equivalence `run_dom` using the Lean 4.33.0 `StateTransition.tr_eval` / `tr_eval_rev` APIs.
- Added `AINew/Simulation/RouteAInvariant.lean`: exact RAM-memory invariant, residual representation invariant, BOS initialization, induction over unary input tokens and complete Route-A simulation contract.
- Added Route-A run-equality and halting-domain examples to `AINew/Tests/RouteA.lean`.
- Re-read the pinned Mathlib 4.33.0 source for `StateTransition.Respects`, `tr_eval`, `tr_eval_rev`, `eval_maximal`, `mem_eval` and `Part.mem_map_iff`; the run-equivalence proof now uses the actual `tr_eval_rev` return shape.
- Corrected explicit `DecidableEq Counter` requirements on machine initialization and unbounded evaluation.

These are source-level additions only. The declarations are not kernel-verified until the pinned Lean/Lake build is executed.

## Known technical risks

1. Lean source may still require elaboration fixes. Static source inspection cannot substitute for a Lean build.
2. The current model module contains source-level proofs for parallel/recurrent equivalence, the one-write read decomposition, normalized denominator updates, zero-gate delta-rule boundaries and one-hot column overwrite. None has yet been elaborated by Lean in this environment.
3. The counter-machine evaluator is fuel-bounded. It preserves the machine configuration and distinguishes fuel exhaustion from halt, but it does not decide nontermination.
4. Route A and Route B now include prompt invariants, local one-step proof chains and shared-contract run equivalence. These remain source-level proof attempts until a Lean build succeeds. Route C, the Minsky compiler and the independent proof audit remain unimplemented.
5. The reference repository has no detected license file. AI-New does not copy its source.


## Kontynuacja prac — stan zdalnego repozytorium (27 grudnia 2026)

Ten checkpoint dotyczy analizy Route B na commicie `467b64f235a31bd97402a7176a42545a5e3680d1`; aktualne wyniki P0 znajdują się w sekcji poniżej.

### Route B — dowody źródłowe obecne

- `AINew/Simulation/RouteB.lean` zawiera dwa heady delta-rule (up/down), zapis `β = 1/2`, `α = 1`, reprezentację slotów wykładniczych, lematy znaku decyzji, konstrukcję transformera, zgodność logitów i ścisłego zwycięzcy.
- `AINew/Simulation/RouteBInvariant.lean` zawiera pełny inwariant promptu, `completeRouteBSimulation`, `runEqB` i `runDomB`, podłączone do wspólnego kontraktu `AINew.Simulation.Interface`.
- `AINew/Tests/RouteB.lean` zawiera przykłady znaku decyzji, zachowania zapisu delta oraz równoważności przebiegu i dziedziny stopu z maszyną licznikową.
- Roadmapa została skorygowana: integracja Route B z Gate 5 i zasadnicza implementacja Gate 6 są oznaczone jako przygotowane na poziomie źródła.

### Otwarte bramki

- Nie wykonano Lean parser/elaborator, Lake dependency resolution, clean build ani kernel-check. Żadna nowa deklaracja Route B nie otrzymuje statusu PASS.
- Brakuje jawnych testów granicznych dla dużych liczników i pełnej kontroli mutacyjnej.
- Route C nie ma jeszcze implementacji.
- Minsky bridge, twierdzenia główne, niezależny audyt i runtime finite-precision pozostają dalszymi etapami.

### Następny krok

Zaimplementować Route C jako osobny moduł: stały key/query, BOS flag, licznik tokenów, dodatni normalizer, reprezentację `c_r/t) i `1/t`, próg `1/2`, następnie włączyć go do `Simulates` i dodać testy. Nie scalać tras przez wspólny skrót matematyczny bez osobnego dowodu ich niezmienników.


## P0 execution checkpoint — 27 December 2026

### Environment probe

| Check | Result | Evidence |
|---|---|---|
| Git executable | AVAILABLE | `git --version` → 2.47.3 |
| Lean executable | MISSING | `lean: command not found` |
| Lake executable | MISSING | `lake: command not found` |
| Clone from GitHub using the active shell | BLOCKED | DNS lookup for github.com failed |
| Lean toolchain declaration | PASS — source configuration | `lean-toolchain` pins `leanprover/lean4:v4.33.0` |
| Mathlib revision | PASS — source configuration | `lakefile.toml` pins `db584cd6d46c92f209a44c0f1c829460d327499d` |
| Clean `lake build` | NOT RUN | Lean/Lake unavailable; no build result can be claimed |

### Static source checks

- Re-fetched all 16 Lean source files from the current remote tree, including a second scan after adding direct `sorryAx` detection.
- Confirmed all 15 project modules imported by `AINew.lean` exist and every Lean file is directly reachable from the default target.
- Lexically masked nested block comments, line comments and strings before scanning source tokens.
- Found no code-scope `sorry`, `sorryAx`, `admit`, `axiom`, `unsafe`, `partial def` or `opaque` declarations.
- Confirmed no unclosed string literals or block comments in the scanned Lean files.
- These checks are static source hygiene only; they do not prove elaboration, type correctness or theorem validity.

### Tooling added

- Added `scripts/audit_lean.py`: parses `lakefile.toml` with Python `tomllib`, enforces the exact Lean 4.33.0 toolchain, Mathlib upstream URL and revision, the `AINew` default target and `lean_lib`, then checks import resolution/reachability and forbidden proof shortcuts including direct `sorryAx` and `axiom` declarations with visibility (`private`/`public`), `protected`, `meta`, `noncomputable`, `unsafe`, `partial`, `nonrec` modifiers and preceding attributes. It masks nested Lean comments and literal string text, preserves executable expressions in `s!`/`m!`/`f!`/Lake `v!` and selected built-in plain-string interpolation contexts (`dbg_trace`, throw/log named error commands, `Macro.trace[...]`, `trace[...]`, `trace_goal[...]`, `println!` and report macros), and masks raw-string contents. The syntax review was checked against the pinned Lean 4.33.0 parser, command, trace, error, IO and Lake DSL source files.
- Added `scripts/tests/test_audit_lean.py`: twenty-three unit tests cover nested comments, plain/interpolated/raw strings, `meta import` graph closure, forbidden proof shortcuts, malformed TOML, and wrong toolchain/Mathlib pins.
- Added `scripts/tests/test_verify_script.py`: five isolated integration tests simulate a successful mocked toolchain, wrong Lean version, missing Lean, missing Lake and `lake build` exit-code propagation.
- Added `docs/LEAN_4_33_PARSER_AUDIT.md`: source-backed notes for exact Lean 4.33.0 declaration modifiers, meta imports, raw strings and interpolation parser contexts, including the limits of lexical detection.
- Added `scripts/route_simulation.py` and `scripts/tests/test_route_simulation.py`: an independent exact-rational finite-state oracle for machine/token equivalence, Route-A and Route-B strict-winner scores, unary prompt feed, emit output, the paired delta-memory invariants, and malformed-input validation. The original six-test simulator suite had previously been reported as **6/6**; two additional malformed-input regression methods have since been added and the expanded eight-method suite has not yet been rerun. The exhaustive default specification covers 450 machines, 3,600 configurations, 13,440 Route-B score states and 188,160 candidate-score comparisons; a further 129-step paired-memory recurrence check passed.
- Updated `scripts/verify.sh`: requires Python 3.11+ for standard-library TOML parsing, records UTC/platform/Git/Python metadata, snapshots branch/HEAD/initial Git status before creating an optional in-repository log, saves full output through `VERIFY_LOG_FILE`, runs all thirty-six tests and the source audit, then enforces Lean 4.33.0, retrieves the pinned Mathlib cache and runs `lake build`.
- A shell-level clean-main harness with mocked Python/Lean/Lake returned exit code 0, preserved `Git working tree at start: CLEAN`, replayed the complete log and invoked Lake in the expected order (`--version`, `exe cache get`, `build`). This validates shell/logging orchestration only; it is not evidence that the earlier 36-method Python suite or a Lean build passed.
- The earlier fifteen-test suite passed on isolated fixtures before the lexical scanner extension. At that earlier checkpoint, the suite contained thirty-six methods: twenty-three audit tests, eight independent Route-A/Route-B simulation tests and five mocked verification-script integration tests. The prior 25-method suite returned **25/25 PASS** on Python 3.13 using temporary fixtures and GitHub blob-matched source snapshots from that earlier commit. Three audit methods and additional mutation cases were added after that 25-method baseline; the 36-method suite at that earlier checkpoint had not yet been rerun; the current suite has since grown to 52 methods and is still awaiting a complete run. A fresh remote-tree scan using the latest lexical rules covered all 16 Lean files and 38 project-import occurrences; all 16 modules were reachable and no forbidden constructs, malformed literals or unresolved project imports were found. The updated lexical masker also passed 32/32 targeted smoke cases, including all recognized interpolation contexts and negative cases for plain/raw strings and escaped braces. A separate JavaScript cross-language oracle using exact `BigInt` dyadic arithmetic independently reproduced the finite Route A/B totals (450 machines, 3,600 configurations, 13,440 Route-B states, 188,160 candidate-score comparisons and 129 memory checkpoints). This oracle is not the committed Python suite. These probes were not the full 36-method unittest suite at that checkpoint, Lean build or kernel check.

### Execution boundary

No paid cloud sandbox or paid compute job was started. Fresh environment probe: Debian 13, Python 3.13.5, no `lean`, `lake`, `elan`, Docker, Podman or Nix. A filesystem-level executable search under `/root`, `/home`, `/usr/local`, `/opt` and `/usr/lib` also found no Lean/Lake/Elan binaries. DNS lookup for `github.com` failed; HTTPS also failed when attempted against a fixed GitHub IP. The active host therefore cannot fetch the pinned toolchain or Mathlib. Consequently, Mathlib resolution, Lean elaboration, `lake build` and kernel replay remain NOT RUN. The next valid action is to execute `sh scripts/verify.sh` in an environment that already has network access and can install/use the pinned Lean toolchain; no source-level check is a substitute.

### Current source status

- Route B has both delta-rule heads with `α = 1` and write strength `β = 1/2`.
- Route B's shared simulation contract, `runEqB` and `runDomB` are present.
- Route B tests include zero and positive decision-sign cases up to 128 paired writes.
- Route C and the Minsky bridge remain open.


### Additional Route-B decision coverage

Added compile-time examples in `AINew/Tests/RouteB.lean` for direct machine `increment` and `emit` instructions, exercising the corresponding cases of `scoreB_strictWinner`. These examples are source additions only; no Lean compilation result is claimed while the pinned toolchain is unavailable.

### Additional P0 configuration-audit hardening — 27 December 2026

- Replaced regular-expression extraction of dependency pins with parsing through Python's standard-library `tomllib`. A fake `rev` or `defaultTargets` line inside a TOML comment can no longer satisfy the audit.
- The audit now requires exactly one `mathlib` dependency and rejects any extra Lake `require` declarations, the approved upstream Git URL, the exact revision `db584cd6d46c92f209a44c0f1c829460d327499d`, Lean `leanprover/lean4:v4.33.0`, and the parsed `AINew` default/library targets, while rejecting every extra Lake `require` declaration.
- Added six mutation tests for comment-only revision pins, wrong Mathlib revision, wrong Lean release, malformed TOML, a commented-out default target and an unapproved Mathlib upstream URL.
- At the earlier TOML-audit checkpoint, the original fifteen-test suite returned 15/15 PASS. Later lexical hardening raised the audit suite to twenty methods, and verification-script simulation added five more; that 25/25 result is a historical baseline only and predates the earlier 36-method checkpoint and the current 52-method suite, which has not yet been rerun.


## Exact-rational mathematical property oracle — 27 December 2026

- Added `scripts/math_property_oracle.py` and `scripts/tests/test_math_property_oracle.py`, plus `docs/MATH_PROPERTY_ORACLE.md`.
- The oracle independently evaluates the exact-rational identities corresponding to `AINew/Model/LinearAttention.lean` using Python `Fraction` arithmetic only.
- Default deterministic sweep: dimensions 1–8 for both key and value spaces, 8 samples per key dimension, 64 generated cases and 768 exact identity checks. Coverage includes rank-one reads, zero and one-hot queries, recurrent/parallel equivalence, additive read and normalizer updates, normalized read with positive denominator, dense delta expansion, zero-strength/zero-decay boundaries, one-hot interpolation and exact overwrite.
- The five new tests passed **5/5** locally on Python 3.13.5. The standalone oracle passed both normal and `python -O` execution. Both committed files passed `py_compile`. Local Git blob hashes matched the remote GitHub blobs: source `96506529b9ee521a3ff22a2c83fae0b0fac5e85e`; tests `d75ad92faef518ddad990993c839fff2dc469d63`.
- At the intermediate mathematical-oracle checkpoint, the Python suite contained 41 methods (23 audit, 8 route simulation, 5 math property oracle and 5 verify-script integration). That 41-method suite was not run as one command; the current total of 52 methods, including the counter-machine suite, is recorded in the later section below. P0 remains BLOCKED, and the Lean build/kernel-check remains NOT RUN.


## Counter-machine semantic oracle — 27 December 2026

- Added `scripts/counter_machine_oracle.py`, `scripts/tests/test_counter_machine_oracle.py` and `docs/COUNTER_MACHINE_ORACLE.md`.
- The independent Python model mirrors `CounterMachine`, `Configuration`, `Counter.step`, `runFuel`, `MachineToken.nextToken` and `applyToken` contracts. It preserves the distinction between saturating `Nat` subtraction in token application and the separate legality predicate for generated decrement tokens.
- **11/11** new unit tests passed locally on Python 3.13.5, both normally and under `python -O`; both files passed `py_compile`.
- Exhaustive finite token/step comparison checked 162 two-label, one-counter machines and 972 configurations with counter values 0–2.
- Identity passed for inputs 0–16 (output n; 4n+2 transitions); double passed for inputs 0–16 (output 2n; 5n+2 transitions); addition passed for all 81 pairs 0–8 (output n+m; 4n+4m+3 transitions).
- Standalone run `python3 scripts/counter_machine_oracle.py --max-input 32` passed 1,155 cases (66 identity/double and 1,089 addition).
- Current repository suite contains 52 test methods: 23 audit, 8 route simulation, 5 exact-rational math oracle, 11 counter-machine oracle and 5 verify-script integration tests. The complete 52-method suite has **not** been run as one command. P0 remains BLOCKED; Lean elaboration, `lake build` and kernel replay remain NOT RUN.


## Lean counter-machine regression programs — source checkpoint

- Added `AINew/Tests/CounterMachine.lean` and imported it from `AINew.lean`, so the examples are part of the default `AINew` target rather than an orphan module.
- The Lean module defines three explicit machines using the actual `CounterMachine`, `Instruction`, `initialConfiguration` and `runFuel` declarations: identity (2 counters / 6 labels), double (2 / 7) and addition (3 / 7).
- Added 39 reducible Lean examples checking halt status, output, cleared counters and exact fuel boundaries. Cases include inputs 0, 1 and 3 for identity/double, (0,0), (1,2) and (3,2) for addition, plus one-transition-short budgets that must report fuel exhaustion while preserving the already-produced output. Four additional assertions check loading the designated second counter with untouched first counter/output, and four check addition with `(0,3)` and `(3,0)`.
- Remote `main` was re-read after the changes. `AINew.lean` imports `AINew.Tests.CounterMachine`; the new file is present on the same branch.
- **Verification limit:** these are source-level Lean examples only. No Lean parser/elaborator, `lake build` or kernel check was run. The file is marked SOURCE-READY, not BUILD-PASS or PROOF-PASS. The full 52-method Python suite is also still awaiting a single complete run.


## Remote import-graph recheck after adding counter-machine examples

- Re-fetched all 17 Lean files from the current `main` tree, including `AINew/Tests/CounterMachine.lean`.
- The default aggregator `AINew.lean` imports `AINew.Tests.CounterMachine`; a dependency walk from `AINew` reached all 17 project modules, with no unreachable project modules and no unresolved project-local imports.
- The walk also encountered the expected external Mathlib imports (`Mathlib`, `Mathlib.Computability.StateTransition`, `Mathlib.Data.Part`). Their resolution is not established by this source-tree check; Lake dependency resolution and Lean elaboration remain NOT RUN.
- The new test module contains 39 `example` declarations. Its blob SHA on the re-fetched remote tree is `053191f00ddc5066ef99fc9f5c77fa73bef042da`.

## Aktualizacja — monotoniczność poprawnie zatrzymanego przebiegu (27 grudnia 2026)

- W `AINew/Machine/Counter.lean` dodano ogólne twierdzenie źródłowe `runFuel_halted_mono`: jeżeli przebieg z budżetem `fuel` zwrócił `halted final`, to budżet `fuel + 1` zwraca dokładnie tę samą konfigurację końcową.
- Dodano również `runFuel_halted_mono_add`, które przez indukcję po dodatkowym paliwie rozszerza gwarancję na każdy budżet `fuel + extra`.
- Dowód rozdziela przypadek zerowego paliwa od rekurencyjnego kroku maszyny. Nie zakłada, że wyczerpanie paliwa oznacza divergence.
- W `scripts/tests/test_counter_machine_oracle.py` dodano test stabilności dla identity i double (wejścia 0–12) oraz addition (81 par 0–8). Dla każdego programu sprawdzane są budżety dokładne, +1/+2/+9 oraz budżet o jeden krok za krótki.
- Testy i twierdzenie są zapisane na `main`, ale nie zostały uruchomione w tej sesji. Nowy test zwiększa zestaw z 52 do **53 metod**; nie podaję wyniku PASS bez wykonania.
- Lean 4.33.0/Lake nadal nie są dostępne, dlatego twierdzenie jest SOURCE-READY, a nie BUILD-PASS/PROOF-PASS. P0 pozostaje BLOCKED, Gate 2 pozostaje IN PROGRESS.

## Aktualizacja — niezmienniki stanów końcowych runFuel (27 grudnia 2026)

- W `AINew/Machine/Counter.lean` dodano `runFuel_halted_final_is_halt`: status `halted` musi wskazywać konfigurację, której bieżąca instrukcja jest `halt`.
- Dodano `runFuel_exhausted_current_is_nonhalt`: status `fuelExhausted` musi wskazywać konfigurację z instrukcją inną niż `halt`.
- W `scripts/tests/test_counter_machine_oracle.py` dodano test wyczerpujący: 162 maszyny, 1 944 konfiguracje i 11 664 przebiegi z paliwem 0–5. Weryfikowane są etykiety wyników i liczba wykorzystanych przejść.
- Liczba metod testowych rośnie z 53 do **54**. Nowy test nie został uruchomiony; nie deklaruję PASS.
- Nowe twierdzenia Lean są SOURCE-READY. Lean 4.33.0/Lake nie są dostępne, więc elaboracja i kernel-check pozostają NOT RUN. Gate 2 IN PROGRESS, P0 BLOCKED.

## Wyniki lokalnej symulacji — oracle maszyn licznikowych (27 grudnia 2026)

- Na podstawie ponownie odczytanych z main plików `scripts/counter_machine_oracle.py` i `scripts/tests/test_counter_machine_oracle.py` odtworzono izolowany katalog testowy.
- 13 metod oracle: **13/13 PASS** w normalnym trybie Pythona oraz **13/13 PASS** z `python -O`.
- `py_compile` obu modułów zakończył się kodem 0.
- Test wyczerpujący potwierdził 162 maszyny, 1 944 konfiguracje oraz 11 664 przebiegi dla budżetów 0–5.
- Osobny sweep programów identity/double/addition przy `--max-input 32` przeszedł **1 155/1 155** przypadków.
- Ograniczenie dowodu wykonania: uruchomiony był izolowany harness oparty na zdalnym źródle, a nie pełny checkout całego repozytorium. Nie oznaczam pełnego zestawu 54 metod jako PASS.
- Lean 4.33.0/Lake nie zostały uruchomione. Nowe twierdzenia pozostają SOURCE-READY, bez elaboracji i kernel-check.

## Aktualizacja — most runFuel / StateTransition.eval (27 grudnia 2026)

- Przeanalizowano źródło przypiętej wersji Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`: `StateTransition.eval` zwraca `Part` stanu terminalnego; `StateTransition.mem_eval` charakteryzuje wynik przez skończoną osiągalność oraz brak następnego kroku; `evalInduction` pozwala indukować po obliczeniu, które rzeczywiście zwraca wynik.
- W `AINew/Machine/Counter.lean` dodano trzy twierdzenia źródłowe: `runFuel_halted_mem_eval`, `eval_mem_runFuel_halted` oraz `runUntilHalt_mem_iff_runFuel_halted`. Łączą one ograniczone wykonanie, nieograniczony wynik częściowy i dokładną wartość wyjściową.
- W `scripts/tests/test_counter_machine_oracle.py` dodano 14. metodę porównującą interpreter z jawnym śladem przejść dla 162 maszyn, 1 944 konfiguracji i 11 664 przebiegów przy paliwie 0–5.
- Niezależny harness tej własności wykonał **11 664/11 664 PASS**. To uruchomienie harnessu referencyjnego, nie uruchomienie nowej metody unittest z pliku repozytorium.
- Historyczne 13/13 testów oracle z poprzedniego checkpointu pozostaje wynikiem dla wcześniejszej wersji modułu. Bieżące 14 metod modułu i pełne 55 metod repozytorium wymagają ponownego uruchomienia.
- Lean 4.33.0/Lake nie są dostępne; wszystkie nowe twierdzenia są SOURCE-READY, bez elaboracji, `lake build` i kernel-check. P0 BLOCKED, Gate 2 IN PROGRESS.

## Aktualizacja — strukturalne programy częściowo rekurencyjne (27 grudnia 2026)

- Dodano `AINew/Machine/StructuredProgram.lean`: skończone AST z konstruktorami zero, successor, left/right projection, pair, compose, primitiveRecursion i mu.
- Denotacja `Program → Nat → Part Nat` wykorzystuje dokładny `Nat.pair` / `Nat.unpair`, `Nat.unpaired`, `Nat.rfind` i monadę `Part` z przypiętego Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`.
- Dodano twierdzenie źródłowe `partrec_denote`, dowodzące indukcyjnie `Nat.Partrec (denote program)` dla każdej konstrukcji. Jest to certyfikat domknięcia AST pod konstruktorami Mathlib; nie jest jeszcze kompilacją do maszyny licznikowej.
- Dodano `AINew/Tests/StructuredProgram.lean` i podłączono moduł oraz testy do `AINew.lean`.
- Dodano `scripts/structured_program_oracle.py` i 8 testów w `scripts/tests/test_structured_program_oracle.py`. Wykonano dokładnie te źródła, których SHA blobów odpowiada plikom remote `main`: **8/8 PASS** normalnie, **8/8 PASS** pod `python -O`, `py_compile` PASS.
- Testy obejmują 4 225 par round-trip i 4 225 kodów unpair/pair, składanie funkcji, rekursję pierwotną dla 81 par parametrów oraz μ z wynikiem i jawnie odróżnionym `SEARCH_LIMIT`.
- Zestaw repozytorium wzrósł z 55 do **63 metod**. Pełny zestaw 63 metod nie został uruchomiony.
- Moduł Lean i przykłady są SOURCE-READY. Lean 4.33.0/Lake, elaboracja i kernel-check pozostają NOT RUN. Gate 8 IN PROGRESS; P0 BLOCKED.

## Aktualizacja — relokacja fragmentów maszyny licznikowej (27 grudnia 2026)

- Dodano `AINew/Machine/CounterRelocation.lean` oraz `AINew/Tests/CounterRelocation.lean`; oba moduły są podłączone do `AINew.lean` w projekcie `Linear-Attention Transformers/`.
- `liftInstruction` i `liftMachine` przenoszą wszystkie etykiety/liczniki źródłowej maszyny do przestrzeni `Option.some`; etykieta `none` jest terminalna. `liftConfiguration` inicjalizuje zarezerwowany licznik `none` wartością zero.
- `step_lift` określa dokładną zgodność pojedynczego przejścia, a `runFuel_lift` przenosi status, konfigurację i liczbę przejść dla dowolnego skończonego budżetu.
- Dodano `scripts/counter_relocation_oracle.py` i 3 metody w `scripts/tests/test_counter_relocation_oracle.py`.
- Lokalny harness, wykorzystujący dokładne nowe źródło oracle/testu i kompatybilny model kontraktu CounterMachine, przeszedł **3/3 PASS** normalnie i **3/3 PASS** pod `python -O`; testy obejmują 1 944 przypadki kroku i 11 664 przebiegi runFuel. `py_compile` PASS. To nie jest pełny checkout ani wykonanie całego suite.
- Liczba metod pełnego zestawu wzrosła z 63 do **66**. Nie uruchomiono pełnego zestawu 66 metod.
- Lean 4.33.0/Lake nie są dostępne; `step_lift`, `runFuel_lift` i przykłady pozostają SOURCE-READY. Elaboracja, `lake build` i kernel-check pozostają NOT RUN. Gate 8 IN PROGRESS; P0 BLOCKED.

## Aktualizacja — sekwencyjny linker dwóch maszyn licznikowych (27 grudnia 2026)

- Dodano `AINew/Machine/CounterComposition.lean` oraz `AINew/Tests/CounterComposition.lean`; oba moduły są podłączone do domyślnego targetu `AINew.lean`.
- `CompositionLabel` rozdziela etykiety pierwszej maszyny, drugiej maszyny i kontrolera transferu. Liczniki są rozdzielone typem `Sum FirstCounter SecondCounter`.
- `composeMachine` zastępuje każde `halt` pierwszego fragmentu testem/dekrementacją rejestru `firstResult`. Wartość dodatnia uruchamia instrukcję kontrolera, która zwiększa `secondInput` i wraca do testu; zero przechodzi do `second.start`.
- `initialCompositionConfiguration` ładuje wejście tylko do wskazanego rejestru pierwszego fragmentu i zeruje wszystkie rejestry drugiego fragmentu; dodano dwa przykłady kontrolne.
- Dodano kontrakty `step_first_fragment` i `step_second_fragment`, potwierdzające zachowanie pojedynczego kroku w obu zwykłych fazach, oraz `step_first_halt_zero`, `step_first_halt_positive`, `step_transfer` i lemmy zachowania obu przestrzeni liczników. Są SOURCE-READY, bez Lean elaboration/kernel-check.
- Dodano `scripts/counter_composition_oracle.py` i 5 metod testowych. Lokalny harness przeszedł **5/5 PASS** normalnie i **5/5 PASS** pod `python -O`; `py_compile` PASS.
- Testy pokrywają transfer wartości 0–12 przy istniejącym celu 0–4 oraz pełne złożenie rejestrowego identity→double dla wejść 0–256 (**257/257 PASS**). Budżet dokładny to `9n+4`; o jeden krok za krótki pozostaje `FUEL_EXHAUSTED`.
- Zestaw repozytorium wzrósł z 66 do **71 metod**. Pełne 71 metod nie zostało uruchomione.
- Ograniczenia: nie ma jeszcze ogólnego twierdzenia Lean o całym przebiegu skomponowanej maszyny względem sekwencyjnego wykonania obu fragmentów; output jest globalny i addytywny, dlatego kompilator strukturalny musi przechowywać wartości w rejestrach, a nie używać `Emit` jako wyniku pośredniego.
- Lean 4.33.0/Lake nadal są niedostępne. Nowe twierdzenia i przykłady pozostają SOURCE-READY; elaboracja, `lake build` i kernel-check NOT RUN. Gate 8 IN PROGRESS; P0 BLOCKED.

## Aktualizacja — dokładna semantyka pętli transferu rejestru (27 grudnia 2026)

- Dodano `AINew/Machine/CounterCompositionLoop.lean` oraz `AINew/Tests/CounterCompositionLoop.lean`; oba moduły podłączono do domyślnego `AINew.lean`.
- `Steps` jest relacją śladów indeksowaną dokładną liczbą przejść. `runFuel_of_steps` łączy taki ślad z obserwacją `runFuel` przy zerowym paliwie na końcowej konfiguracji.
- `transferStores_first_zero` i `transferStores_second_add` formalizują arytmetykę transferu: dla źródła `n` po `n` cyklach źródło jest zero, a rejestr docelowy ma wartość początkową plus `n`. Dodatkowe lemmy `transferStores_first_other` i `transferStores_second_other` zachowują pozostałe rejestry.
- `transfer_loop_steps` formalizuje kompletną ścieżkę o dokładnej długości `2*n+1`; `transfer_loop_prefix_steps` formalizuje prefiks `2*n` przed ostatnim skokiem zero.
- `runFuel_transfer_loop_status` dowodzi, że dokładny budżet kończy w `second.start`, z wynikiem HALTED tylko wtedy, gdy druga maszyna zaczyna od `halt`; w przeciwnym razie zwraca FUEL_EXHAUSTED na stanie wejściowym drugiej maszyny.
- `runFuel_transfer_loop_one_short` dowodzi, że budżet `2*n` pozostaje na pierwszym punkcie testu z wyzerowanym źródłem i nie wykonuje końcowego skoku do drugiej maszyny.
- W `scripts/tests/test_counter_composition_oracle.py` dodano szósty test. Obejmuje 257 wartości źródłowych × 3 początkowe wartości celu (0, 3, 11): **771** przebiegów z budżetem `2*n+1` i **771** przebiegów z budżetem `2*n`.
- Lokalny Python 3.13 harness referencyjny, odtworzony z kontraktu oracle, przeszedł **6/6 testów**. Nie uruchomiono dokładnego pliku testowego z pełnego checkoutu; nie jest to wynik `scripts/verify.sh` ani pełnego zestawu repozytorium.
- Liczba metod repozytorium wzrosła z 71 do **72**. Pełny zestaw 72 metod nie został uruchomiony.
- Lean 4.33.0/Lake nie są dostępne: nowe twierdzenia i przykłady pozostają SOURCE-READY. Elaboracja, `lake build` i kernel-check są NOT RUN. Gate 8 IN PROGRESS; P0 BLOCKED.

## Aktualizacja — twierdzenie o sekwencyjnej kompozycji śladów (27 grudnia 2026)

- Rozszerzono `AINew/Machine/CounterCompositionLoop.lean` o `Steps.append`, `steps_first_fragment` i `steps_second_fragment`. Lemy przenoszą dowolne skończone ślady komponentów do rozłącznych przestrzeni etykiet/rejestrów linkera.
- `compose_steps_of_sequential_steps` skleja trzy ślady: wykonanie pierwszej maszyny do instrukcji `halt` z wynikiem `n`, transfer `n` w `2*n+1` krokach oraz wykonanie drugiej maszyny od dokładnego stanu po transferze. Długość śladu linkera wynosi `firstFuel + ((2*n+1) + secondFuel)`.
- `runFuel_compose_of_sequential_steps` wiąże ślad z ewaluatorem `runFuel`. Dwa twierdzenia rozróżniają statusy końcowe: `runFuel_compose_halted` (druga maszyna kończy na `halt`) i `runFuel_compose_exhausted` (druga maszyna kończy ślad na aktywnej instrukcji).
- `runUntilHalt_compose_mem` przenosi wynik do częściowej semantyki `StateTransition.eval`: wyjście końcowe należy do `runUntilHalt` linkera, gdy oba komponenty mają dostarczone skończone ślady, a drugi ślad kończy się `halt`.
- Dodano przykłady Lean: pierwszy komponent wykonuje `Emit`, transferuje wartość 2, drugi komponent zwiększa rejestr i zatrzymuje się; exact total budget = 7, a global output zachowuje wartość 1. Drugi przykład sprawdza końcowy `FUEL_EXHAUSTED`, trzeci membership w `runUntilHalt`.
- Rozszerzono istniejącą metodę `test_composed_register_identity_then_double`: dla 257 wejść wykonuje podział pełnego przebiegu na prefiks pierwszego komponentu i pozostały suffix, sprawdzając, że oba dają identyczną konfigurację końcową. Liczba metod nie zmienia się: 6 w module kompozycji, 72 w całym repozytorium.
- Dodano `docs/COUNTER_SEQUENTIAL_COMPOSITION.md` z kontraktem, wynikami źródłowymi i otwartymi obowiązkami.
- **Status dowodu:** twierdzenia oraz przykłady są SOURCE-READY. Lean 4.33.0/Lake nie są dostępne; elaboracja, `lake build` i kernel-check pozostają NOT RUN. Nie deklaruję PROOF-PASS.
- **Granica matematyczna:** dowiedziono kierunkowe zachowanie dla zadanych skończonych śladów; odwrotna dekompozycja każdego śladu linkera oraz równoważność divergence w obu kierunkach pozostają otwarte. Gate 8 IN PROGRESS; P0 BLOCKED.

## Aktualizacja — odwrotna symulacja segmentów linkera (27 grudnia 2026)

- Rozszerzono `AINew/Machine/CounterCompositionLoop.lean` o `FirstNamespaceTrace` i `firstNamespaceTrace_iff_steps`. Relacja wymaga, aby każdy krok pozostał w przestrzeni `.first`; odwrotne twierdzenie odzyskuje dokładny ślad pierwszej maszyny. Ten warunek jest konieczny, ponieważ cykle transferu mogą wracać do etykiety `.first` i nie wolno ich błędnie włączać do śladu komponentu.
- Dodano `step_first_fragment_inv`, `step_second_fragment_inv`, `steps_second_fragment_iff`, `step_transfer_inv` i `step_first_halt_inv`. Pozwalają odzyskać źródłową instrukcję dla zwykłych kroków komponentów oraz jednoznacznie sklasyfikować oba rodzaje przejścia na granicy pierwszego `halt`.
- Dodano `Steps.deterministic`, `Steps.final_unique` i `Steps.length_unique_of_halted_final`. Ostatnie dwa twierdzenia wykorzystują deterministyczność i terminalność końcowego stanu.
- `transfer_loop_terminal_trace_unique` odwraca pętlę transferu dla przypadku, w którym `second.start` jest terminalny: każdy skończony ślad z pierwszego haltu do stanu zatrzymanego musi kończyć się kanoniczną konfiguracją po transferze i mieć długość `2*n+1`.
- Dodano regresje Lean w `AINew/Tests/CounterCompositionLoop.lean`: równoważność śladów w pierwszej przestrzeni, równoważność drugiego komponentu, deterministyczność, odwrotne klasyfikatory kroku/transferu oraz terminalna jednoznaczność transferu.
- `scripts/counter_composition_oracle.py` otrzymał `reverse_first_step`, `reverse_second_step`, `reverse_transfer_step`, `classify_first_halt_boundary` i `BoundaryKind`. W `scripts/tests/test_counter_composition_oracle.py` dodano dwie metody regresyjne: odwrotną klasyfikację kroków w 162 małych maszynach i odwrócenie transferu dla kombinacji etykieta powrotu × wartości źródła × wartości celu.
- Liczba metod modułu kompozycji wzrosła z 6 do **8**, a liczba metod w repozytorium z 72 do **74**. Nie uruchomiono nowych testów ani pełnego zestawu 74 metod w tym checkoutcie; nie podaję wyniku PASS.
- Dodano `docs/COUNTER_REVERSE_SIMULATION.md`. Zaktualizowano README i Gate 8.
- **Granica matematyczna:** reverse jest udowodnione źródłowo dla segmentów, które pozostają w jednym namespace, oraz dla terminalnego przypadku transferu. Nie ma jeszcze odwrotnej dekompozycji dowolnego śladu od pierwszego startu do aktywnego drugiego komponentu, ani pełnej równoważności partiality/divergence.
- Lean 4.33.0/Lake nie są dostępne: elaboracja, `lake build` i kernel-check pozostają NOT RUN. Nowe twierdzenia są SOURCE-READY, nie PROOF-PASS. Gate 8 IN PROGRESS; P0 BLOCKED.

## Aktualizacja — pełna dekompozycja skończonych śladów FIRST → SECOND (27 grudnia 2026)

- Dodano gramatykę `SequentialLinkedRun` w `AINew/Machine/CounterCompositionLoop.lean`. Konstruktor `firstStep` zapisuje zwykły krok niehaltingowy pierwszego programu; `transferRound` zapisuje dokładnie dwa przejścia (dekrementacja rejestru wyniku i inkrementacja wejścia drugiego programu); `enterSecond` zapisuje zero-exit i dowolny skończony ślad drugiego programu.
- `SequentialLinkedRun.sound` dowodzi, że każdy certyfikat tej gramatyki daje ślad `Steps` linkera o dokładnie zadanej liczbie przejść.
- `steps_compose_decompose` dowodzi odwrotności dla każdego skończonego śladu, którego początek jest osadzony w przestrzeni `.first`, a koniec w przestrzeni `.second`. Dowód odzyskuje każdy zwykły krok, każdą kompletną parę transferu i przejście zero do drugiego namespace. Nie wymaga terminalności drugiego punktu końcowego.
- `steps_second_preserves_first` dowodzi, że dowolny skończony suffix wykonywany w `.second` zachowuje wszystkie liczniki przestrzeni `.inl`; dzięki temu dekompozycja odzyskuje dokładny store pierwszego programu na końcu.
- Dodano przykład Lean z pierwszym komponentem wykonującym `Emit`, dwiema rundami transferu i drugim komponentem kończącym się na aktywnej instrukcji. Prefix ma sześć przejść i kończy się `FUEL_EXHAUSTED`; zastosowano również `steps_compose_decompose` do odzyskania certyfikatu.
- Oracle `scripts/counter_composition_oracle.py` rozszerzono o `TransferCycle`, `LinkedTraceDecomposition` i `decompose_linked_execution`. Raport zachowuje trace pierwszego i drugiego komponentu, pełne cykle transferu, niedokończony transfer oraz jawne rozliczenie wszystkich przejść.
- Dodano dwie metody regresyjne: kompletne identity→double z aktywnym wejściem drugiego programu i pełnym suffixem (wejścia 0–16); częściowe ślady kończące się przed halt pierwszego komponentu lub w fazie TRANSFER (wejścia 1–16). Testy kontrolują również kolejność źródłowych wartości transferu i naprzemienność faz.
- Liczba metod testowych wzrosła z 74 do **76**, w tym 10 w oracle kompozycji. Nowe testy zostały zapisane w repozytorium, ale nie zostały uruchomione. Pełny zestaw 76 metod pozostaje NOT RUN.
- Dodano `docs/COUNTER_FULL_DECOMPOSITION.md`; zaktualizowano Gate 8, README i indeks projektów.
- **Zakres twierdzenia:** pełna dekompozycja obejmuje ślady FIRST-start → SECOND-endpoint, również gdy drugi endpoint jest aktywny. Nie obejmuje jeszcze dowolnych częściowych śladów kończących się w FIRST lub w środku TRANSFER; Pythonowy oracle rejestruje takie częściowe przebiegi, ale nie zastępuje formalnego twierdzenia Lean.
- Lean 4.33.0/Lake nie są dostępne: elaboracja, `lake build` i kernel-check pozostają NOT RUN. Twierdzenia są SOURCE-READY, nie PROOF-PASS. Gate 8 IN PROGRESS; P0 BLOCKED.

## Aktualizacja — obliczalne inwarianty certyfikatu dekompozycji (27 grudnia 2026)

- Zmieniono `SequentialLinkedRun` z `Prop` na `Type (max u (max v (max w x)))`. To konieczne: wcześniejsze próby definiowania funkcji `Nat` przez eliminację wielokonstruktorowego dowodu z `Prop` były niedozwolone w Lean. Certyfikat jest teraz wartością danych; jego pola dowodowe nadal pozostają typami propozycji.
- Dodano obliczalne projekcje `firstStepCount`, `transferRoundCount`, `secondStepCount` i `firstHaltValue`.
- `SequentialLinkedRun.final_result_zero` dowodzi, że pierwszy rejestr wyniku jest wyzerowany w końcowym store.
- `SequentialLinkedRun.transferRoundCount_eq_firstHaltValue` dowodzi, że liczba kompletnych rund transferu jest równa wartości pierwszego rejestru wyniku na pierwszej granicy halt.
- `SequentialLinkedRun.fuel_decomposition` dowodzi dokładnego rozkładu paliwa: `firstStepCount + (2*transferRoundCount + 1 + secondStepCount)`; `fuel_decomposition_using_firstHaltValue` podstawia bezpośrednio wartość `n`.
- Dodano trzy przykłady dla aktywnego złożenia: jedna instrukcja FIRST, dwie rundy transferu, zero instrukcji SECOND; dokładny budżet to `1 + (2*2 + 1 + 0) = 6`.
- To są kolejne deklaracje źródłowe. Lean 4.33.0 elaboracja, `lake build`, kernel-check oraz testy Python nadal NOT RUN; nie oznaczam żadnej z nich jako PROOF-PASS.

## Aktualizacja — dekompozycja każdego skończonego prefiksu FIRST/TRANSFER/SECOND (27 grudnia 2026)

- Dodano `SequentialLinkedPrefix` jako obliczalny certyfikat w `Type`. Konstruktor `stopFirst` reprezentuje zerowy prefiks w FIRST; `firstStep` zwykły krok pierwszego programu; `stopTransfer` pojedynczy krok dekrementacji do fazy TRANSFER; `transferRound` pełną parę dekrementacja/inkrementacja; `enterSecond` zero-exit i dowolny skończony suffix drugiego programu.
- `SequentialLinkedPrefix.sound` dowodzi, że każdy certyfikat generuje dokładny ślad linkera.
- `steps_from_second_decompose` odwraca dowolny suffix rozpoczynający się w SECOND i odzyskuje źródłowy ślad drugiej maszyny oraz jego końcową konfigurację.
- `steps_compose_prefix_decompose` dowodzi odwrotnej dekompozycji dla każdego skończonego śladu zaczynającego się w FIRST, niezależnie od fazy końcowej. Dowód rozróżnia stop w FIRST, pojedynczy krok do TRANSFER, kompletne rundy transferu i przejście do SECOND.
- Dodano przykłady Lean: zerowy prefiks w FIRST, prefiks kończący się w TRANSFER po dekrementacji i pełny prefiks kończący się w aktywnym SECOND.
- Wcześniejszy `steps_compose_decompose` pozostaje wyspecjalizowanym twierdzeniem dla pełnego crossing FIRST→SECOND; nowy `steps_compose_prefix_decompose` obejmuje wszystkie fazy endpointu.
- Liczba metod Python pozostaje **76** (10 w oracle kompozycji); nowych metod unittest nie dodano i pełny zestaw nadal NOT RUN.
- **Zakres nadal otwarty:** dwukierunkowa równoważność semantyki nieograniczonej oraz zachowanie/odbicie divergence. Lean 4.33.0 elaboracja, `lake build`, kernel-check pozostają NOT RUN. SOURCE-READY, nie PROOF-PASS; Gate 8 IN PROGRESS, P0 BLOCKED.

## Aktualizacja — big-step, Part i divergence dla CounterMachine (27 grudnia 2026)

- Dodano `AINew/Machine/CounterBigStep.lean` i podłączono go do `AINew.lean`.
- `BigStep` jest indukcyjną relacją skończonego zakończenia: konstruktor `halt` rozpoznaje instrukcję terminalną; konstruktor `step` łączy rzeczywisty krok maszyny z dalszą relacją.
- `BigStep.to_runFuel` i `runFuel_halted_to_BigStep` dowodzą obu kierunków zgodności z ograniczonym ewaluatorem; `BigStep.iff_exists_runFuel` podaje równoważność jako jedno twierdzenie.
- `runUntilHalt_mem_iff_BigStep` wiąże relację big-step z członkostwem wyniku w istniejącym `Part Nat` zbudowanym na `StateTransition.eval`.
- `BigStep.deterministic` dowodzi jednoznaczności outputu dla danego stanu początkowego.
- `Diverges` wymaga wyczerpania każdego skończonego budżetu; `Diverges.active_frontier` dodatkowo gwarantuje, że każdy osiągnięty frontier ma instrukcję niebędącą `halt`.
- `no_BigStep_iff_Diverges` oraz `runUntilHalt_no_output_iff_Diverges` dowodzą zachowania i odbicia divergence dla semantyki pojedynczej maszyny licznikowej.
- Dodano `AINew/Tests/CounterBigStep.lean`: regresje dla natychmiastowego halt, Emit→halt, deterministycznego wyniku, self-increment loop, braku wyniku `Part` oraz aktywnych frontierów dla każdego skończonego paliwa.
- Zestaw Python pozostaje **76 metodami**; dodano regresje Lean, nie nowe metody unittest. Żadna nowa deklaracja nie została jeszcze elaborowana ani sprawdzona przez kernel.
- **Zakres nadal otwarty:** przeniesienie semantyki big-step i równoważności divergence na AST `StructuredProgram`, wraz z kompilacją do maszyn licznikowych i dowodem zachowania semantyki.
- Lean 4.33.0, `lake build`, kernel-check i pełny zestaw Python pozostają NOT RUN. SOURCE-READY, nie PROOF-PASS; Gate 8 IN PROGRESS; P0 BLOCKED.

## Aktualizacja — pierwszy podzbiór kompilatora StructuredProgram (27 grudnia 2026)

- Dodano `AINew/Machine/CounterCompilation.lean` oraz `AINew/Tests/CounterCompilation.lean`; oba moduły są zaimportowane przez domyślny `AINew.lean`.
- `CompiledProgram` ustala ABI z typami rejestrów i jawnymi portami `inputCounter` oraz `resultCounter`. `denoteCompiled` odczytuje dedykowany rejestr przez `runUntilHaltRegister`; nie traktuje globalnego `Emit` jako wyniku funkcji.
- `zeroMachine`/`zeroCompiled` kompilują Zero. `successorMachine`/`successorCompiled` kompilują Successor przez pętlę decrement/increment; `successor_register_bigStep_aux` i `successorCompiled_correct` określają wynik w rejestrze.
- `RegisterBigStep`, `runUntilHaltRegister`, `RegisterBigStep.to_steps`, `step_shiftOutput` i `RegisterBigStep.output_shift` łączą wartość rejestrową z dokładnymi śladami oraz zachowują poprzedni efekt `Emit` podczas kompozycji.
- `composeCompiled_registerBigStep` dowodzi skończonego wyniku po linkerze dla dwóch maszyn kończących z rejestrowym wynikiem; `composeCompiled_preserves_values` przenosi ten fakt na członkostwo w `Part`.
- `compileSupported` przyjmuje Zero, Successor i rekurencyjne Composition. Konstruktorów `leftProjection`, `rightProjection`, `pair`, `primitiveRecursion` i `mu` nie kompiluje — zwraca `none`, bez maszyn zastępczych.
- `compileSupported_preserves_defined_results` dowodzi kierunkowego zachowania wartości dla wszystkich przyjmowanych programów, w tym zagnieżdżonego Composition. Nie dowodzi odwrotnej kompletności ani nie obsługuje pozostałych konstruktorów.
- Testy Lean obejmują wartości Zero/Successor, routing ABI, jeden poziom i zagnieżdżone Composition, semantyczne zachowanie AST oraz fail-closed dla pięciu niezaimplementowanych konstruktorów.
- Liczba metod Python pozostaje **76** (bez nowych testów unittest). Nowe regresje są w Lean i nie były elaborowane.
- **Status:** SOURCE-READY. Lean 4.33.0 elaboracja, `lake build`, kernel-check i pełny zestaw Python pozostają NOT RUN. Gate 8 IN PROGRESS; P0 BLOCKED.
- **Pozostałe obowiązki na tym checkpointcie:** reverse/completeness preservation dla nieobsługiwanych konstruktorów AST; projekcje, Pair, primitive recursion i μ-search; pełna równoważność definedness/undefinedness dla całego AST. Rejestr-copy został formalizowany w kolejnym checkpointcie poniżej.

## Aktualizacja — pełna równoważność Part dla przyjmowanego podzbioru AST (27 grudnia 2026)

- Dodano `compileSupported_total`: każdy zaakceptowany AST jest totalny, bo kompilator przyjmuje wyłącznie Zero, Successor i Composition złożone z zaakceptowanych dzieci.
- Dodano `compileSupported_reflects_defined_results`: jeśli skompilowana maszyna ma zdefiniowany wynik, ten sam wynik należy do Part źródłowego AST. Dowód najpierw odzyskuje źródłową wartość z totalności, a następnie używa jednoznaczności `Part.mem_unique`.
- Dodano `compileSupported_correct_iff`: członkostwo dowolnej wartości w źródłowym Part jest równoważne członkostwu tej wartości w semantyce skompilowanej maszyny, dla każdego programu przyjętego przez kompilator.
- Dodano regresje Lean dla dokładnej równoważności Zero, Successor, Zero→Successor, zagnieżdżonej Composition oraz totalności przyjmowanego AST.
- Zakres nie obejmuje pełnego AST: projekcje, Pair, primitive recursion i μ-search nadal zwracają `none`; ich kompilacja oraz zachowanie/odbicie undefinedness i divergence pozostają otwarte.
- Liczba metod Python pozostaje **76**; nie dodano nowych metod unittest. Regresje Lean nie były elaborowane.
- Lean 4.33.0 elaboracja, `lake build`, kernel-check i pełny zestaw Python pozostają NOT RUN. SOURCE-READY, nie PROOF-PASS; Gate 8 IN PROGRESS; P0 BLOCKED.

## Aktualizacja — źródłowo-preserving register-copy macro (27 grudnia 2026)

- Dodano `AINew/Machine/CounterCopy.lean` oraz `AINew/Tests/CounterCopy.lean`; oba moduły są zaimportowane przez domyślny `AINew.lean`.
- `copyMachine` to konkretna maszyna z trzema rejestrami (source, destination, scratch) i sześcioma etykietami; używa wyłącznie istniejących instrukcji increment, zero/decrement i halt.
- `copy_forward_steps` realizuje fazę kopiowania w `3*n+1` krokach; `copy_restore_steps` przywraca source w `2*n+1` krokach; `copy_steps` daje pełny ślad `5*n+2`.
- `runFuel_copy_exact` kończy w stanie `(source=n, destination=old+n, scratch=0, output=oldOutput)`. `runFuel_copy_one_short` kończy z dokładnie jednym przejściem do wykonania: końcowym zero-testem z label 3.
- `copy_register_bigStep` i `copy_register_part_correct` wiążą wartość docelowego rejestru z semantyką big-step i `Part`.
- Dodano `scripts/counter_copy_oracle.py` i `scripts/tests/test_counter_copy_oracle.py` (6 metod). Testy pokrywają źródło 0–33, additive destination 20×20, exact/one-short fuel, zachowanie Emit, walidację wejść i deterministyczność. Izolowany harness: 6/6 PASS normalnie, 6/6 PASS pod `python -O`; `py_compile` PASS.
- Inwentarz Python wzrósł z 76 do **82 metod w 9 plikach testowych**. Pełny zestaw repozytorium pozostaje NOT RUN jako jeden checkout.
- Zakres następny: Cantor pair/unpair — kompilacja `leftProjection`, `rightProjection` i `pair`; wymagane są dalsze makra arytmetyczne i dowody zachowania.
- Lean 4.33.0 elaboracja, `lake build` i kernel-check pozostają NOT RUN. SOURCE-READY, nie PROOF-PASS; Gate 8 IN PROGRESS; P0 BLOCKED.

## Aktualizacja — czterorejestrowe makro mnożenia (28 grudnia 2026)

- Dodano `AINew/Machine/CounterArithmetic.lean` i `AINew/Tests/CounterArithmetic.lean`; oba moduły są zaimportowane przez domyślny `AINew.lean`.
- `multiplyMachine` wykorzystuje cztery rejestry: multiplicand, multiplier, accumulator, scratch oraz sześć aktywnych etykiet sterujących. Używa wyłącznie instrukcji zero/decrement, increment i halt.
- Kontrakt: `(a,b,r,0,O) -> (a,0,r+a*b,0,O)`. Mnożna jest zachowana, mnożnik zużyty, iloczyn dodany do akumulatora, scratch wyzerowany, historia `Emit` niezmieniona.
- `multiply_copy_forward_steps` kosztuje `3*a+1`, `multiply_copy_restore_steps` `2*a+1`, a pojedynczy dodawczy cykl `multiply_copy_steps` `5*a+2`.
- `multiply_steps` dowodzi kompletnego śladu o długości `b*(5*a+3)+1`; `multiply_prefix_steps` dowodzi prefiksu o jedną instrukcję krótszego. `runFuel_multiply_exact` i `runFuel_multiply_one_short` określają dokładne stany graniczne.
- `multiplyAccumulator_eq` łączy rekurencję powtarzanego dodawania z `accumulator+a*b`; `multiply_steps_result` daje `RegisterBigStep`, a `multiply_part_correct` członkostwo w semantyce `Part` odczytującej rejestr wyniku.
- Dodano niezależny `scripts/counter_arithmetic_oracle.py` i 6 metod testowych: siatka operandów 0–12 z wieloma akumulatorami, exact/one-short budget, zachowanie ABI, przypadki zerowe, walidacja wejść i deterministyczność. Izolowany harness: 6/6 PASS normalnie, 6/6 PASS pod `python -O`; `py_compile` PASS.
- Inwentarz Python wzrósł z 82 do **88 metod w 10 plikach testowych**. Pełny zestaw repozytorium pozostaje NOT RUN jako jeden checkout.
- Makro jest fundamentem arytmetycznym dla Cantora, ale nie realizuje jeszcze `Nat.pair`/`Nat.unpair`; porównanie, square-root/decode oraz integracja projekcji i Pair pozostają otwarte.
- Lean 4.33.0 elaboracja, `lake build` i kernel-check pozostają NOT RUN. SOURCE-READY, nie PROOF-PASS; Gate 8 IN PROGRESS; P0 BLOCKED.

## Aktualizacja — źródłowo-preserving comparator naturalnych (28 grudnia 2026)

- Dodano `AINew/Machine/CounterCompare.lean` i `AINew/Tests/CounterCompare.lean`; oba moduły są zaimportowane przez domyślny `AINew.lean`.
- `compareMachine` używa sześciu rejestrów: left, right, scratch-left, scratch-right, result-code i stałego zero-sentinel. Wynik: `0=LT`, `1=EQ`, `2=GT`.
- Porównanie wykonuje równoległe dekrementacje, odkłada zużyte jednostki w scratch, rozpoznaje jedną z trzech relacji i odtwarza obie strony. Przy scratch=0 oba wejścia pozostają bez zmian; dla ogólnego scratch finalne wartości to `left+scratchLeft` i `right+scratchRight`, a scratch jest wyzerowany.
- `compareCode_succ_succ` oraz `compareFuel_succ_succ` formalizują niezmienniczość porównania i kosztu po jednej wspólnej iteracji.
- `compare_restore_right_steps`, `compare_restore_left_steps`, `compare_restore_steps` dowodzą odzyskania rejestrów. `compare_steps_aux` i `compare_steps` dowodzą kompletnego śladu z dokładnym, kawałkami zdefiniowanym `compareFuel` dla LT/EQ/GT.
- `runFuel_compare_exact` dowodzi terminalnego stanu, a `compare_part_correct` wiąże kod relacji z semantyką rejestrowego `Part`.
- Dodano niezależny `scripts/counter_compare_oracle.py` i 6 metod testowych. Niezależny model sprawdzony dla 10 000 dokładnych wykonań (operandy 0–24, scratch 0–3) i 768 one-short granic (operandy 0–15, trzy kombinacje scratch). Wyniki i stany końcowe zgodne z wzorem `compareFuel`.
- Inwentarz Python wzrósł z 88 do **94 metod w 11 plikach testowych**. Pełny zestaw unittest nadal NOT RUN jako jeden checkout.
- Comparator jest przygotowaniem dla warunku `a < b` w definicji `Nat.pair`; nie implementuje jeszcze gałęzi wielomianowych, `max/min` ani `Nat.unpair`.
- Lean 4.33.0 elaboracja, `lake build` i kernel-check pozostają NOT RUN. SOURCE-READY, nie PROOF-PASS; Gate 8 IN PROGRESS; P0 BLOCKED.

### Uzupełnienie — formalne dekodowanie kodów comparatora

- Dodano `compareCode_eq_zero_iff`, `compareCode_eq_one_iff` i `compareCode_eq_two_iff`, które wiążą rejestr wyniku odpowiednio z `left < right`, `left = right` i `right < left`.
- Dodano trzy przykłady Lean dla tych równoważności. Inwentarz Python nie zmienił się: 94 metody w 11 plikach.
- Nadal SOURCE-READY. Lean 4.33.0 elaboracja, `lake build` i kernel-check NOT RUN.

## Aktualizacja — odejmowanie nasycające oraz jednoprzebiegowe min/max (29 grudnia 2026)

### `CounterSubtract`
- Dodano `AINew/Machine/CounterSubtract.lean` i `AINew/Tests/CounterSubtract.lean`; oba moduły są zaimportowane przez domyślny `AINew.lean`.
- `subtractMachine` używa dwóch rejestrów i trzech etykiet. Oblicza `R0 = Nat.sub left right`; R1 kończy z `Nat.sub right (left+1)`. Globalny output pozostaje niezmieniony. Makro jest destrukcyjne.
- Dokładny koszt: `2*right+1`, gdy `right≤left`, w przeciwnym razie `2*left+2`. Dowody: `subtractFuel_succ_succ`, `subtract_steps`, `runFuel_subtract_exact`, `subtract_part_correct`.
- Niezależny oracle i 7 metod unittest sprawdzone na parach 0–40, dokładnym one-short frontier, różnicy nasycającej, prawym residuum, walidacji i deterministyczności. Izolowany harness: 7/7 PASS normalnie, 7/7 PASS pod `python -O`; `py_compile` PASS.

### `CounterMinMax`
- Dodano `AINew/Machine/CounterMinMax.lean` i `AINew/Tests/CounterMinMax.lean`; oba moduły są zaimportowane przez domyślny `AINew.lean`.
- `minMaxMachine` używa czterech rejestrów i dziewięciu etykiet. R0/R1 to zużywane wejścia, R2 akumuluje minimum, R3 maksimum. Makro dodaje wyniki do dowolnych początkowych akumulatorów i nie zmienia globalnego output.
- Jedna maszyna oblicza oba ekstrema w jednym przebiegu; dokładny koszt to `2*(left+right)+2`. Dowody: `minMax_steps`, `runFuel_minMax_exact`, `minMax_part_correct_min`, `minMax_part_correct_max`.
- Niezależny oracle i 7 metod unittest sprawdzone dla operandów 0–40, różnych akumulatorów, one-short frontier, siatki 61×61, przypadków zerowych, walidacji i deterministyczności. Izolowany harness: 7/7 PASS normalnie, 7/7 PASS pod `python -O`; `py_compile` PASS.

### Stan i granice
- Inwentarz Python wzrósł z 94 do **108 metod w 13 plikach testowych**. Pełny zestaw repozytorium pozostaje NOT RUN jako jeden checkout.
- Oba moduły zostały dodane do importów default targetu. Dodano dokumenty `COUNTER_SUBTRACT_MACRO.md` i `COUNTER_MINMAX_MACRO.md`.
- `CounterSubtract` i `CounterMinMax` nie są jeszcze podłączone do `compileSupported`; to samodzielne prymitywy rejestrowe. Oba zużywają wejścia — wymagane jest wcześniejsze kopiowanie, gdy źródła mają być zachowane.
- Następny zakres: podniesienie do kwadratu przez mnożenie, przy zachowaniu/duplikacji wejścia; następnie dokładne gałęzie `Nat.pair` i dopiero potem `Nat.unpair`.
- Lean 4.33.0 elaboracja, `lake build`, kernel-check i pełny zestaw Python pozostają NOT RUN. SOURCE-READY, nie PROOF-PASS; Gate 8 IN PROGRESS; P0 BLOCKED.

### Uzupełnienie — połączenie min/max z Mathlib

- Dodano `counterMin_eq_nat_min` oraz `counterMax_eq_nat_max`, dowodzące dokładnej zgodności funkcji wynikowych maszyny z `Nat.min` i `Nat.max` z Mathlib.
- Dodano dwie regresje Lean dla tych równości. Inwentarz Python nie zmienił się: 108 metod w 13 plikach.
- Nadal SOURCE-READY. Lean 4.33.0 elaboracja, `lake build` i kernel-check pozostają NOT RUN.

## Checkpoint — Square i Cantor Pairing (31 grudnia 2026)

- Zmienione pliki: `AINew/Machine/CounterSquare.lean`, `AINew/Machine/CantorPairing.lean`, `AINew/Tests/CounterSquareCantor.lean`, dwa pliki oracle/testów Python oraz importy `AINew.lean`.
- Square: wejście pozostaje jawnie pierwszym składnikiem kontraktu, wynik to `input*input`, a budżet copy→multiply ma postać `5*input^2 + 8*input + 3`.
- Cantor: obie gałęzie są jawne i związane z definicją `Nat.pair`; testy obejmują `<`, `>`, diagonalę oraz przypadki brzegowe.
- Oracle izolowany: kontrakty Square/Cantor oraz konkretna `squareMachine` sprawdzone dla 0–12; exact 13/13 i one-short 13/13 PASS, a wcześniejszy zestaw kontraktów 5/5 normalnie i pod `python -O`; `py_compile` PASS. Pełny zestaw repozytorium NOT RUN.
- Lean 4.33.0/Lake/kernel-check NOT RUN. SOURCE-READY, nie PROOF-PASS. Następne obowiązki: rzeczywista maszyna Square, lowering obu projekcji i Pair, a następnie integer square root/`Nat.unpair`.


## Checkpoint — formalny Square trace i Nat.unpair (31 grudnia 2026)

- Formalny kod Square zawiera pełny rozkład śladu kopiowania, przywracania źródła i mnożenia oraz wiąże go z `runFuel` i rejestrowym `Part`.
- Dekoder `cantorUnpairBySqrt` jest definicyjnie równy `Nat.unpair`; dodano identyczności `pair ∘ unpair` i `unpair ∘ pair`.
- Fresh verification: pliki zostały ponownie odczytane po zapisie; Lean executable/Lake nie są dostępne w środowisku, więc elaboracja i kernel-check pozostają `NOT RUN`.
- `compileSupported` nadal fail-closed dla projekcji i Pair. To jest świadomie nieukończony etap integracyjny, a nie PASS.

## Checkpoint — kontrakt projekcji (2 stycznia 2027)

- Formalnie zdefiniowano lewą i prawą projekcję przez `Nat.unpair`/`Nat.sqrt`.
- Udowodniono zgodność z Mathlib oraz odzyskiwanie obu współrzędnych po `cantorPair`.
- Dodano regresje Lean dla kodu `27 = cantorPair 2 5`.
- To nie jest jeszcze lowering do `CounterMachine`; `compileSupported` pozostaje fail-closed dla projekcji i Pair. Kernel-check pozostaje `NOT RUN`.
