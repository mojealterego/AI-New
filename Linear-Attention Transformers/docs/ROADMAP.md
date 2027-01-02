# Roadmap AI-New

Statusy: DONE wyłącznie po wykonaniu i sprawdzeniu; IN PROGRESS dla aktywnej implementacji; PLANNED dla pracy jeszcze niewykonanej. Sam opis lub obecność pliku nie oznacza PASS. Checkbox [x] oznacza, że dany artefakt lub definicja zostały przygotowane; nie oznacza przejścia bramki ani udanego kompilowania. Bramy 0–5 pozostają otwarte do czasu clean build i testów; BLOCKED wskazuje udokumentowaną przeszkodę wykonawczą.

## Gate 0 — Source and reproducibility baseline

Status: BLOCKED — clean build nie może zostać uruchomiony w bieżącym środowisku (brak Lean/Lake i niedostępny DNS do GitHub); audyt statyczny, 23 testy audytora, 8 testów niezależnej symulacji, 5 testów oracle matematycznego, 14 testów semantyki maszyn, 8 testów programów strukturalnych, 3 testy relokacji maszyn, 10 testów kompozycji maszyn i 5 testów integracyjnych `verify.sh` (łącznie 76 metod) są przygotowane, ale nie zastępują builda.

Zakres:
- [x] przeanalizować dostarczony PDF arXiv:2612.39772v1;
- [x] zidentyfikować źródłową formalizację wskazaną przy pracy;
- [x] ustalić wersje Lean 4.33.0 i Mathlib 4.33.0;
- [x] potwierdzić, że referencyjny commit 5927054 odpowiada autorowi Shaotong Sun;
- [x] wykryć brak pliku LICENSE w repozytorium referencyjnym;
- [x] utworzyć oryginalną bazę AI-New bez kopiowania nieobjętego licencją kodu;
- [x] dodać `scripts/audit_lean.py` do kontroli niedozwolonych konstrukcji, w tym bezpośredniego `sorryAx`, `unsafe axiom` oraz wyrażeń interpolacji stringów, i zamknięcia grafu importów (kontrola statyczna, nie kernel-check);
- [x] dodać 23 testy jednostkowe audytora (mutation tests TOML, interpolowanych/raw stringów, `meta import` i modyfikatorów `axiom`) i włączyć je do `scripts/verify.sh`;
- [x] dodać 5 testów integracyjnych `verify.sh` z atrapami Lean/Lake;
- [x] dodać niezależny oracle `scripts/route_simulation.py` i 8 testów: wyczerpujące przejścia/score routes, znak i ograniczenie decyzji, dwie pamięci delta-rule, prompt unary i output emit;
- [x] przechwycić Git branch/HEAD/initial status przed utworzeniem pliku logu, aby raport nie oznaczał własnego logu jako zmiany wejściowej;
- [x] uruchomić poprzedni zestaw 25 testów na Python 3.13 — 25/25 PASS;
- [ ] uruchomić pełny zestaw 71 metod testowych po dodaniu audytora parsera, symulatora tras, oracle matematycznego, oracle maszyny licznikowej, regresji monotoniczności paliwa i oracle programów strukturalnych (w tym Lake `v!`, `throwNamedError`, `Macro.trace`, `trace`, `println!` i testy dodatkowych zależności Lake);
- [ ] uruchomić czysty build na przypiętym toolchainie;
- [ ] zapisać pełny raport reprodukowalności.

Kryterium zamknięcia: clean build i testy na Lean 4.33.0/Mathlib 4.33.0 oraz artefakt z wersjami, komendami i wynikami.

## Gate 1 — Exact mathematical core

Status: IN PROGRESS

Zakres:
- [x] typy Vec, Matrix nad ℚ;
- [x] iloczyn skalarny, macierz-wektor i iloczyn zewnętrzny;
- [x] struktura pamięci (S, z);
- [x] additive write i odczyt vanilla/normalized;
- [x] delta-rule update;
- [x] dodać twierdzenie równoważności odczytu równoległego i rekurencyjnego (wymaga jeszcze clean build);
- [x] dodać rozkład odczytu po pojedynczym zapisie i aktualizację normalizatora (wymagają jeszcze clean build);
- [x] dodać twierdzenie overwrite dla one-hot key w delta-rule (wymaga jeszcze clean build);
- [x] dodać lemmy graniczne dla β = 0 i α = 0 (wymagają jeszcze clean build);
- [x] dodać przykłady testowe dla odczytu z pamięci, normalizatora i delta-rule (wymagają jeszcze clean build);
- [x] niezależny evaluator dokładnych wartości wymiernych oraz testy własności dla wymiarów klucza i wartości 1–8: 64 deterministyczne przypadki, 768 sprawdzonych tożsamości (nie zastępuje kernel-check);
- [x] porównanie evaluatorowych wyników z równaniami algebraicznymi rdzenia: odczyt rank-one, zero/one-hot query, recurrent/parallel, additive/normalized read i granice delta-rule; dodano mutacje usunięcia członu cross-term i użycia starego mianownika (nie jest to automatyczny odczyt ani kompilacja kodu Lean).

Kryterium zamknięcia: wszystkie definicje i lemmy kompilują się; testy własnościowe pokrywają przypadki graniczne i odrzucają błędne mutacje wzorów.

## Gate 2 — Counter machine semantics

Status: IN PROGRESS

Zakres:
- [x] instrukcje increment, zero/decrement, emit, halt;
- [x] konfiguracja i deterministyczny krok;
- [x] inicjalizacja input counter;
- [x] evaluator z ograniczeniem paliwa;
- [x] dodać twierdzenia deterministyczności kroku oraz charakterystyki instrukcji halt (wymagają jeszcze clean build);
- [x] niezależne programy identity, double i dodawanie w evaluatorze Python; testy: identity/double dla wejść 0–16, dodawanie dla par 0–8 (nie zastępuje testów i dowodów Lean);
- [x] dodać compile-time przykłady Lean dla identity, double i dodawania w `AINew/Tests/CounterMachine.lean` oraz podłączyć plik do domyślnego targetu przez `AINew.lean` (SOURCE-READY, nie kernel-checked);
- [ ] uruchomić elaborację tych przykładów i kernel-check na przypiętym Lean 4.33.0;
- [x] dodać dwukierunkowy most `runFuel_halted_mem_eval` / `eval_mem_runFuel_halted` między ograniczonym ewaluatorem a `StateTransition.eval` (SOURCE-READY, kernel-check oczekuje);
- [x] dodać `runUntilHalt_mem_iff_runFuel_halted`: membership wyjścia unbounded iff skończony budżet zwraca konfigurację halted o tym wyjściu (SOURCE-READY, kernel-check oczekuje);
- [x] dodać porównanie ewaluatora z jawnym śladem skończonych przejść; niezależny harness: 11 664/11 664 PASS, unittest oczekuje na uruchomienie;
- [x] dodać przykłady zero/decrement, emit, natychmiastowego stopu i wyczerpania paliwa (wymagają jeszcze clean build).
- [x] dodać ogólne twierdzenie `runFuel_halted_mono`: zwiększenie paliwa po osiągniętym halt zachowuje identyczną konfigurację końcową (SOURCE-READY, kernel-check oczekuje).
- [x] uogólnić własność na dowolny przyrost paliwa przez indukcję: `runFuel_halted_mono_add` (SOURCE-READY, kernel-check oczekuje).
- [x] dodać niezależną regresję monotoniczności paliwa dla identity/double (0–12) i addition (81 par 0–8), w tym budżet dokładny, +1/+2/+9 i budżet o krok za krótki (test dodany; wykonanie oczekuje).
- [x] uruchomić 13-metodowy oracle maszyn w odizolowanym harnessie na podstawie bieżących plików main: 13/13 PASS normalnie, 13/13 PASS pod `python -O`, `py_compile` PASS (nie jest to pełny checkout repozytorium);
- [ ] uruchomić wszystkie 76 metod testowych w pełnym zestawie repozytorium;
- [x] dodać twierdzenia, że wynik `halted` wskazuje instrukcję halt, a `fuelExhausted` instrukcję niehaltingową (SOURCE-READY, kernel-check oczekuje);
- [x] dodać i uruchomić wyczerpujący test tych statusów: 162 maszyny, 1 944 konfiguracje, 11 664 przebiegi dla paliwa 0–5 (11 664/11 664 PASS w izolowanym harnessie);

Kryterium zamknięcia: semantyka i własności przechodzą build; testy nie mylą wyczerpania paliwa z dowodem diverging.

## Gate 3 — Transformer and decoder formalization

Status: IN PROGRESS

Zakres:
- [x] embedding token-only bez positional encoding;
- [x] vanilla/normalized/delta heads jako tryby rozłączne;
- [x] residual stream, FFN ReLU i unembedding;
- [x] aktualizacja pamięci wszystkich headów przed jakimkolwiek odczytem;
- [x] recurrent model state: attention memory plus ostatni residual;
- [x] theorem feed_output_irrelevant;
- [x] greedy argmax ze stałym porządkiem tie-break;
- [x] odczyt niepustego promptu i predykaty stop/output;
- [x] bounded decoding z rozróżnieniem stopped/fuelExhausted;
- [x] unbounded run jako częściowa wartość Mathlib Part Nat;
- [x] przykłady end-to-end dla rzeczywistego jednowarstwowego transformera Route A;
- [x] twierdzenie strict-winner → greedy argmax dla dowolnej kompletnej listy tokenów;
- [ ] clean build i uruchomienie wszystkich przykładów.

Kryterium zamknięcia: pełny forward pass i dekoder mają formalne definicje, unbounded semantykę stopu i wykonane testy end-to-end po clean build.

## Gate 4 — Route A: vanilla linear attention

Status: IN PROGRESS

Zakres:
- [x] kodowanie tokenów BOS/input/step(label, operation);
- [x] semantyka operacji noop/increment/decrement/emit oraz warunek legalności dekrementacji;
- [x] twierdzenie: brak następnego tokenu wtedy i tylko wtedy, gdy maszyna stoi na halt;
- [x] przestrzeń współrzędnych residual stream i jej rozkład sumy skończonej;
- [x] embedding tokenu: one-hot label, one-hot key, signed value;
- [x] konstrukcja jednej vanilla attention head;
- [x] twierdzenia projekcji WK/WV/WQ;
- [x] twierdzenie, że zapis headu aktualizuje slot pamięci dokładnie jak operacja licznika;
- [x] twierdzenie, że query odczytuje testowany licznik;
- [x] ReLU zero-test oraz FFN zapisujący zero-test features;
- [x] unembedding i abstrakcyjny wzór score;
- [x] ścisły zwycięzca Route A dla każdego niehaltingowego stanu;
- [x] jednowarstwowy kompilator i zgodność pojedynczego forward pass warstwy;
- [x] twierdzenie, że skompilowany forward pass zwraca residual reprezentujący stan po operacji;
- [x] zgodność logitów skompilowanego transformera z funkcją score;
- [x] twierdzenie ścisłego zwycięzcy dla logitów skompilowanego transformera;
- [x] przykłady regresyjne dla maszyny double, prompt input, pamięci i wyjścia;
- [ ] clean build i kernel-check wszystkich twierdzeń;
- [x] indukcyjny invariant reprezentacji dla promptu BOS + unary input;
- [x] połączenie z unbounded decoder i formalne StateTransition.Respects;
- [x] równoważność halting/stop oraz zgodność liczby emitów na całym przebiegu przez StateTransition.eval;
- [x] twierdzenia run_eq i run_dom dla Route A;
- [ ] clean build i kernel-check wszystkich twierdzeń.

Checkboxy oznaczają obecność kodu i sformułowanych dowodów, a nie zaliczenie kompilacji.

Kryterium zamknięcia: dla dowolnej maszyny licznikowej i legalnej konfiguracji wykazany jest jeden token na jeden krok, a indukcja po całym przebiegu łączy kompilator z semantyką maszyny; wszystkie twierdzenia przechodzą Lean kernel. Obecne twierdzenie run_eq zakłada kontrakt Route A i nie może zostać uznane za PASS przed clean build.

## Gate 5 — Shared simulation theorem

Status: IN PROGRESS

Zakres:
- [x] generyczna relacja SimRel łącząca model state, token, liczniki, label i output;
- [x] wspólny kontrakt Simulates z start/feed/decide/stop/output;
- [x] theorem StateTransition.Respects dla jednego kroku maszyny i dekodera;
- [x] unbounded run_eq dla częściowych funkcji Part Nat;
- [x] run_dom: równoważność dziedzin stopu;
- [x] testy run_eq i run_dom dla maszyny Route A;
- [x] podpiąć Route B do tego samego kontraktu (`completeRouteBSimulation`, `runEqB`, `runDomB` oraz przykłady w `AINew/Tests/RouteB.lean`; nadal wymaga clean build);
- [ ] podpiąć Route C do tego samego kontraktu;
- [ ] clean build i kernel-check wszystkich twierdzeń.

Kryterium zamknięcia: wspólny theorem przechodzi build i jest używany przez wszystkie trzy trasy.

## Gate 6 — Route B: delta rule

Status: IN PROGRESS — implementacja i kontrakt symulacji obecne; testy brzegowe oraz kernel-check pozostają otwarte

Zakres:
- [x] dwa heady: up/down;
- [x] proof slots 1 - 2^-a oraz 1 - 2^-b;
- [x] proof dodatniego/ujemnego znaku decyzji;
- [x] proof ścisłego znaku decyzji dla zera i dodatniego licznika (bez założenia stałego marginesu);
- [ ] test brzegowy liczników zero i dużych wartości;
- [ ] jawny warunek decay gate α = 1.

Kryterium zamknięcia: formalny proof dla delta rule bez pozornego rozszerzania na sigmoidowe α < 1.

## Gate 7 — Route C: normalized linear attention

Status: PLANNED — następny etap implementacji

Zakres:
- [ ] constant key/query;
- [ ] BOS flag i licznik liczby tokenów;
- [ ] dodatniość normalizatora;
- [ ] reprezentacja c_r/t i 1/t;
- [ ] proof znaku decyzji przez próg 1/2;
- [ ] testy normalizatora i przypadków granicznych.

Kryterium zamknięcia: formalny proof Route C oraz dowód niezerowego dodatniego mianownika.

## Gate 8 — Minsky universality bridge

Status: IN PROGRESS — kompilator źródłowo-preserving obejmuje totalny podzbiór Zero/Successor/Composition z dwukierunkową równoważnością Part; projekcje, Pair, primitive recursion i μ-search oraz pełne zachowanie undefinedness/divergence pozostają otwarte.

Zakres:
- [x] język strukturalnych programów częściowo rekurencyjnych: zero, successor, projekcje, pair, composition, primitive recursion i μ-search;
- [x] denotacja `Nat → Part Nat` z dokładnym kodowaniem `Nat.pair`/`Nat.unpair`;
- [x] twierdzenie `partrec_denote`: każdy program AST jest certyfikowany przez `Nat.Partrec`;
- [x] import i przykłady regresyjne w domyślnym targetcie `AINew.lean`;
- [x] niezależny bounded oracle i 8 testów dla wszystkich konstruktorów (nie zastępuje Lean kernel-check);
- [x] dodać izolowanie fragmentu maszyny przez namespace `Option.some` i zarezerwować `none` dla łącznika; twierdzenia `step_lift` i `runFuel_lift` (SOURCE-READY, kernel-check oczekuje);
- [x] dodać 3 testy oracle relokacji: 1 944 przypadki pojedynczego kroku i 11 664 przebiegi ograniczone; 3/3 PASS w lokalnym harnessie normalnie oraz pod `python -O` (nie jest to pełny checkout);
- [x] dodać linker dwóch maszyn z rozłącznymi przestrzeniami `Sum` i pętlą przekazania rejestru wyniku do rejestru wejściowego (SOURCE-READY; pełny run theorem oczekuje);
- [x] dodać 5 testów oracle kompozycji: transfer dla 13×5 par wartości oraz identity→double dla wejść 0–256 (257 przypadków) z dokładnym i skróconym paliwem; 5/5 PASS w izolowanym harnessie normalnie i pod `python -O`;
- [x] dodać formalną relację śladów `Steps` i twierdzenie `runFuel_of_steps`, łączące dokładną długość śladu z zerowym budżetem na stanie końcowym (SOURCE-READY, kernel-check oczekuje);
- [x] sformalizować pełną pętlę przekazania: `transfer_loop_steps` dowodzi dokładnie `2*n+1`, `transfer_loop_prefix_steps` dokładnie `2*n`; dodać kontrakty `runFuel_transfer_loop_status` oraz `runFuel_transfer_loop_one_short` (SOURCE-READY, kernel-check oczekuje);
- [x] dowieść własności rejestrów po transferze: źródło = 0, cel = wartość początkowa + n, pozostałe rejestry zachowane, output bez zmian w przebiegu transferu (SOURCE-READY, kernel-check oczekuje);
- [x] dodać szósty test granic paliwa: 771 budżetów dokładnych i 771 budżetów krótszych o krok dla źródeł 0–256 i celów 0/3/11; lokalny model referencyjny 6/6 PASS (nie pełny checkout);
- [x] udowodnić kierunkowe twierdzenie dla skończonych śladów: `compose_steps_of_sequential_steps` skleja pierwszy ślad, transfer `2*n+1` i drugi ślad; `runFuel_compose_of_sequential_steps` wyznacza dokładny budżet sumaryczny (SOURCE-READY, kernel-check oczekuje);
- [x] dowieść statusu końcowego skomponowanego `runFuel`: `runFuel_compose_halted` oraz `runFuel_compose_exhausted` rozróżniają terminalny `halt` od aktywnej instrukcji drugiego fragmentu (SOURCE-READY, kernel-check oczekuje);
- [x] powiązać wynik skończonego złożenia z semantyką częściową: `runUntilHalt_compose_mem` daje przynależność wyjścia do `Part` dla dwóch zakończonych śladów (SOURCE-READY, kernel-check oczekuje);
- [x] odwrócić symulację śladów pozostających w przestrzeni pierwszego fragmentu przez `FirstNamespaceTrace` i `firstNamespaceTrace_iff_steps` (SOURCE-READY, kernel-check oczekuje);
- [x] odwrócić symulację całych śladów drugiego fragmentu przez `steps_second_fragment_iff` oraz pojedynczy krok przez `step_second_fragment_inv` (SOURCE-READY, kernel-check oczekuje);
- [x] dodać odwrotne klasyfikatory przejścia kontrolera transferu i granicy `halt`: `step_transfer_inv`, `step_first_halt_inv`;
- [x] dowieść jednoznaczności stanu i długości dwóch śladów kończących się w stanie terminalnym (`Steps.final_unique`, `Steps.length_unique_of_halted_final`);
- [x] odwrócić transfer do terminalnego wejścia drugiego komponentu: `transfer_loop_terminal_trace_unique` dowodzi jedynego stanu końcowego i długości `2*n+1` (SOURCE-READY, ograniczenie: `second.start` musi być `halt`);
- [x] zdefiniować gramatykę `SequentialLinkedRun` z trzema konstruktorami: zwykły krok pierwszego fragmentu, pełna runda transferu oraz wejście do drugiego fragmentu z dowolnym skończonym suffixem (SOURCE-READY, kernel-check oczekuje);
- [x] dowieść `SequentialLinkedRun.sound`: każdy certyfikat dekompozycji daje dokładny ślad linkera;
- [x] dowieść `steps_compose_decompose`: każdy skończony ślad rozpoczynający się w pierwszym namespace i kończący w drugim rozkłada się na zwykłe kroki pierwszego programu, wszystkie kompletne rundy transferu, zero-exit i ślad drugiego programu; endpoint drugiego programu może być aktywny (SOURCE-READY, kernel-check oczekuje);
- [x] dowieść zachowania pierwszej przestrzeni liczników podczas dowolnego suffixu drugiego programu przez `steps_second_preserves_first`;
- [x] zmienić certyfikat `SequentialLinkedRun` na obliczalny `Type`, aby bez eliminacji `Prop` obliczać liczbę kroków każdego segmentu;
- [x] dodać projekcje `firstStepCount`, `transferRoundCount`, `secondStepCount`, `firstHaltValue` oraz dowód `final_result_zero` i równości liczby rund z wartością pierwszego rejestru;
- [x] udowodnić dokładny wzór `fuel_decomposition_using_firstHaltValue`: `T = T_first + (2*n+1) + T_second` (SOURCE-READY, kernel-check oczekuje);
- [x] dodać oracle `decompose_linked_execution` z reprezentacją pełnych cykli transferu oraz częściowych przebiegów FIRST/TRANSFER/SECOND; dodać 2 regresje dekompozycji dla pełnych, aktywnych i częściowych stanów (dodane, wykonanie oczekuje);
- [x] dodać fazowo-zupełną gramatykę `SequentialLinkedPrefix`: zero-krokowy endpoint FIRST, zwykłe kroki FIRST, częściowy transfer po dekrementacji, pełne rundy transferu oraz dowolny suffix SECOND;
- [x] dodać `AINew/Machine/CounterBigStep.lean`: indukcyjną relację `BigStep`, obie strony równoważności z `runFuel` i `Part`, deterministyczność outputu, `Diverges.active_frontier`, `no_BigStep_iff_Diverges` i `runUntilHalt_no_output_iff_Diverges` (SOURCE-READY, kernel-check oczekuje);
- [x] dodać regresje Lean halt / Emit / nieskończony self-increment, w tym niehaltujący frontier dla każdego skończonego budżetu; dołączyć moduł do default targetu `AINew.lean`;
- [x] dodać rejestr-wynikową semantykę `RegisterBigStep` i `runUntilHaltRegister`, bez utożsamiania `Emit` z wynikiem funkcji;
- [x] skompilować `Program.zero` do maszyny natychmiast zatrzymującej się z wynikiem w dedykowanym rejestrze;
- [x] skompilować `Program.successor` przez pętlę dekrementacji wejścia i inkrementacji rejestru wyniku; dowód `successor_register_bigStep_aux` i `successorCompiled_correct`;
- [x] zdefiniować ABI `CompiledProgram` z jawnymi portami `inputCounter`/`resultCounter` i semantyką Part odczytującą rejestr;
- [x] składać skompilowane programy przez istniejący linker; `composeCompiled_registerBigStep` uwzględnia historyczny offset `Emit`, a `composeCompiled_preserves_values` zachowuje kierunkowo określone wyniki;
- [x] zdefiniować `compileSupported`: Zero, Successor i rekurencyjne Composition są przyjmowane; projekcje, Pair, primitive recursion i μ-search zwracają jawne `none` (fail closed);
- [x] udowodnić `compileSupported_preserves_defined_results` dla wszystkich przyjmowanych AST; zakres jest forward-only (SOURCE-READY, kernel-check oczekuje);
- [x] udowodnić `compileSupported_total`, odwrotną refleksję `compileSupported_reflects_defined_results` i `compileSupported_correct_iff`: dokładna dwukierunkowa równoważność członkostwa `Part` dla zaakceptowanego podzbioru totalnego (SOURCE-READY, kernel-check oczekuje);
- [x] dodać regresje Lean dla Zero, Successor, zagnieżdżonej Composition, ABI oraz odrzucania nieobsługiwanych konstruktorów; podłączyć testy do default targetu (wykonanie Lean NOT RUN);
- [x] dowieść `SequentialLinkedPrefix.sound`, `steps_from_second_decompose` oraz `steps_compose_prefix_decompose`: każdy skończony prefiks od FIRST rozkłada się niezależnie od tego, czy kończy się w FIRST, TRANSFER czy SECOND (SOURCE-READY, kernel-check oczekuje);
- [x] dodać regresje Lean dla endpointu FIRST bez kroków, endpointu TRANSFER w połowie rundy i aktywnego endpointu SECOND;
- [x] dla `CounterMachine` udowodnić równoważność big-step ↔ bounded `runFuel` ↔ membership w `Part`, jednoznaczność wyniku oraz no-big-step ↔ `Diverges` ↔ brak wyniku `Part` (SOURCE-READY, kernel-check oczekuje);
- [ ] rozszerzyć kompilację i dwukierunkową poprawność na wszystkie konstruktory AST, w szczególności projekcje, Pair, primitive recursion i μ-search;
- [ ] elaboracja Lean 4.33.0 i kernel-check AST oraz przykładów;
- [x] semantyka big-step dla `CounterMachine` z deterministycznym outputem i równoważnością divergence (SOURCE-READY, kernel-check oczekuje);
- [ ] semantyka big-step i divergence dla `StructuredProgram` po kompilacji do maszyn licznikowych;
- [x] pierwszy podzbiór kompilacji AST do `CounterMachine`: Zero, Successor i rekurencyjne Composition (SOURCE-READY; pełny kompilator pozostaje otwarty);
- [ ] dowód pełnej poprawności kompilacji w obie strony dla wszystkich konstruktorów AST;
- [x] dodać 3-rejestrowy makro kopiowania: source preserved, destination += source, scratch = 0, output invariant; exact cost `5*n+2`, one-short frontier and register-valued Part theorem (SOURCE-READY, kernel-check oczekuje);
- [x] dodać niezależny oracle Python oraz 6 testów kopiowania; 6/6 PASS normalnie i pod `python -O`, `py_compile` PASS (izolowany harness);
- [x] dodać źródłowo-preserving comparator `compareMachine`: trójstanowy wynik LT/EQ/GT, zachowanie obu wejść, przywrócenie scratch i dokładne `compareFuel` dla wszystkich trzech relacji (SOURCE-READY, kernel-check oczekuje);
- [x] udowodnić `compare_steps_aux`, `compare_steps`, `runFuel_compare_exact` i `compare_part_correct`, z kosztem zależnym od `min(a,b)` oraz początkowych scratchów;
- [x] dodać niezależny oracle comparator i 6 metod testowych; model sprawdzony dla 10 000 dokładnych wykonań i 768 granic one-short; pełny checkout unittest NOT RUN;
- [x] dodać 4-rejestrową maszynę mnożenia: multiplicand preserved, multiplier consumed, accumulator += multiplicand×multiplier, scratch=0, output invariant;
- [x] udowodnić `multiply_steps` z dokładnym kosztem `b*(5*a+3)+1`, prefiks o jeden krok krótszy, wynik big-step i członkostwo w `Part`;
- [x] dodać niezależny oracle mnożenia i 6 testów; 6/6 PASS normalnie i pod `python -O`, `py_compile` PASS (izolowany harness);
- [x] dodać i formalizować rejestr-wynikowe porównanie naturalnych `compareMachine`, zachowujące oba operandy i odtwarzające scratch; LT/EQ/GT kodowane przez 0/1/2 (SOURCE-READY, kernel-check oczekuje);
- [x] dodać nasycające odejmowanie `subtractMachine`: R0=`Nat.sub a b`, dokładny koszt piecewise, `runFuel_subtract_exact` i `subtract_part_correct` (SOURCE-READY, kernel-check oczekuje);
- [x] dodać jednoprzebiegową maszynę `minMaxMachine`: R2 += min(a,b), R3 += max(a,b), wejścia zużywane, exact fuel `2*(a+b)+2`; `minMax_steps`, `runFuel_minMax_exact` i dwa twierdzenia Part (SOURCE-READY, kernel-check oczekuje);
- [x] dowieść `counterMin_eq_nat_min` i `counterMax_eq_nat_max`, wiążąc wyniki maszyny bezpośrednio z `Nat.min` i `Nat.max` Mathlib;
- [x] dodać niezależne oracle i po 7 testów dla subtract i min/max; oba moduły 7/7 PASS normalnie i pod `python -O`, `py_compile` PASS (izolowane harnessy);
- [ ] zbudować maszynę `square` z zachowaniem wejścia i dowodem exact-fuel/Part;
- [ ] obliczyć obie gałęzie Mathlib `Nat.pair` przez porównanie, mnożenie, dodawanie i udowodnić zgodność z definicją biblioteczną;
- [ ] zbudować integer square root/decode dla `Nat.unpair`; podłączyć `leftProjection`, `rightProjection` i `pair` do `compileSupported` z dwukierunkowym dowodem semantycznym;
- [ ] testy kompilacji identity, double oraz μ-search/funkcji częściowej po wdrożeniu brakujących makr;

Kryterium zamknięcia: unconditional theorem Minsky'ego w Lean, bez sorry.

## Gate 9 — Main theorems

Status: PLANNED

Zakres:
- [ ] theorem Turing-completeness vanilla;
- [ ] theorem Turing-completeness delta;
- [ ] theorem Turing-completeness normalized;
- [ ] universal partial recursive function;
- [ ] undecidable halting dla każdego wariantu;
- [ ] statements oddzielone od proof construction.

Kryterium zamknięcia: wszystkie twierdzenia przechodzą kernel Lean i zgadzają się z challenge file.

## Gate 10 — Independent proof audit

Status: PLANNED

Zakres:
- [ ] Mathlib-only challenge;
- [ ] comparator typów twierdzeń i identyczności definicji;
- [ ] axiom audit wszystkich deklaracji;
- [ ] wykluczenie sorry, axiom, opaque, unsafe, partial w proof-critical scope;
- [ ] kernel replay w świeżym środowisku;
- [ ] mutation tests dla semantyki, head types i tez;
- [ ] raport trusted base oraz jawne ograniczenia audytu.

Kryterium zamknięcia: komplet audytu i dowód, że kontroler odrzuca zmienione twierdzenia.

## Gate 11 — Finite-precision runtime

Status: PLANNED — oddzielny kontrakt

Zakres:
- [ ] implementacja niezależnego runtime na liczbach wymiernych/float;
- [ ] symulator zaokrągleń FP16/BF16/FP32;
- [ ] pomiar błędu i marginów logitów;
- [ ] testy driftu, overflow, underflow, NaN/Inf i anulowania;
- [ ] testy losowych sekwencji i długich przebiegów;
- [ ] porównanie tras A/B/C;
- [ ] raport bit-budget i failure boundary.

Kryterium zamknięcia: powtarzalny raport eksperymentalny. Runtime nie otrzymuje etykiety Turing-complete na mocy modelu exact-ℚ.

## Gate 12 — Practical architecture adapters

Status: PLANNED — badania i rozszerzenia

Zakres:
- [ ] osobna analiza RMSNorm i output normalization;
- [ ] osobna analiza SwiGLU/SiLU;
- [ ] osobna analiza sigmoidowych bramek i decay;
- [ ] integracje Qwen/Kimi/DeltaNet jako adaptery;
- [ ] testy kontraktów i niezmienników;
- [ ] jawny status każdego gap: proved / experimentally supported / unsupported.

Kryterium zamknięcia: żadne rozszerzenie nie dziedziczy twierdzenia formalnego bez dowodu adaptacji.

## Gate 13 — Performance and release

Status: PLANNED

Zakres:
- [ ] benchmark czasu kroku i kosztu pamięci;
- [ ] p50/p95/p99 opóźnień;
- [ ] profile CPU/RAM/GPU i skalowania precyzji;
- [ ] reproducible build;
- [ ] release notes i SBOM zależności;
- [ ] rollback wersji artefaktów;
- [ ] dokumentacja API i przykłady.

Kryterium zamknięcia: publikacja dopiero po przejściu wszystkich wymaganych testów, audytu i kontroli licencji.

## Zasada statusów

Plik, opis, wygenerowany kod lub zielony status w CI nie wystarczają do PASS. Każdy punkt zamyka się dowodem: build, theorem, test, audyt lub mierzalny artefakt.

### Aktualizacja — Square i Cantor Pairing (31 grudnia 2026)

- Dodano `AINew/Machine/CounterSquare.lean` z jawnie zachowanym wejściem, wynikiem `n*n`, kontraktem akumulatora oraz budżetem kompozycji `copy → multiply`: `5*n*n + 8*n + 3`.
- Dodano `AINew/Machine/CantorPairing.lean` z dwiema gałęziami Mathlib `Nat.pair`: dla `left < right` wynik `right*right+left`, w przeciwnym razie `left*left+left+right`; `cantorPair_eq_nat_pair` wiąże definicję jawną z `Nat.pair`.
- Dodano regresje Lean `CounterSquareCantor.lean` oraz niezależny oracle Python z 8 testami kontraktów, granic i walidacji wejścia.
- Dodano również konkretną `squareMachine` z pięcioma rejestrami: źródło, kopia-mnożnik, akumulator wyniku oraz dwa scratchy. Oracle wykonał exact/one-short frontier dla wejść 0–12; formalny dowód `Steps`/`runFuel` dla tej maszyny i integracja z `compileSupported` pozostają osobnym obowiązkiem. Lean 4.33.0, Lake i kernel-check pozostają `NOT RUN`; status `SOURCE-READY`, nie `PROOF-PASS`.

### Aktualizacja — formalny Square trace i Nat.unpair decode (31 grudnia 2026)

- Dodano `square_copy_forward_steps`, `square_copy_restore_steps`, `square_copy_steps`, `square_product_forward_steps`, `square_product_restore_steps`, `square_product_cycle_steps`, `square_multiply_steps_aux`, `square_steps`, `runFuel_square_exact` i `square_part_correct`.
- Dodano `cantorUnpairBySqrt` oraz twierdzenia `cantorUnpairBySqrt_eq_nat_unpair`, `cantorPair_unpair` i `unpair_pair`.
- Nadal otwarte jest rzeczywiste lowering `leftProjection`, `rightProjection` i `pair` w `compileSupported`; nie podstawiono atrap ani maszyn semantycznie niezgodnych.
- Lean/Lake/kernel-check: `NOT RUN`; status `SOURCE-READY`, nie `PROOF-PASS`.

### Aktualizacja — kontrakty projekcji przed loweringiem (2 stycznia 2027)

- Dodano `leftProjectionResult` i `rightProjectionResult` oparte na formalnym `cantorUnpairBySqrt`.
- Dodano twierdzenia `leftProjectionResult_eq`, `rightProjectionResult_eq`, `leftProjectionResult_pair` i `rightProjectionResult_pair`.
- Te twierdzenia zamykają kontrakt matematyczny projekcji, ale nie są jeszcze maszyną licznikową. `compileSupported` nadal zwraca `none` dla projekcji i Pair do czasu ukończenia rzeczywistego dekodera counter-machine.
