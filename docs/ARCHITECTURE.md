# Architektura AI-New

## Cel systemu

Zbudować audytowalny silnik obliczeniowy oparty na modelu transformera z liniową uwagą, którego podstawowe własności są zapisane formalnie w Lean 4. Rozdzielamy model matematyczny, maszynę abstrakcyjną, symulację, dekoder, warstwę wykonawczą i audyt.

Nie utożsamiamy uniwersalności obliczeniowej z jakością modelu językowego ani z AGI.

## Warstwy

### 1. Mathematical Core

Moduł: AINew/Model/LinearAttention.lean

Odpowiedzialność:
- typy wektorów i macierzy nad ℚ;
- dokładny iloczyn skalarny i iloczyn zewnętrzny;
- pamięć liniowej uwagi (S, z);
- zapis i odczyt vanilla/normalized;
- aktualizacja delta-rule.

Wprowadzone własności:
- odczyt równoległy jest równy odczytowi z rekurencyjnego stanu;
- odczyt vanilla po pojedynczym zapisie ma postać starego odczytu plus wkład (v · (k · q));
- normalizator zmienia się o k · q;
- dla one-hot key, α = β = 1, delta-rule nadpisuje wskazaną kolumnę;
- przypadki β = 0 i α = 0 mają osobne lemmy.

Niezmienniki:
- pamięć początkowa jest zerowa;
- S' = S + v kᵀ dla vanilla/normalized;
- konstrukcja Route C musi dowieść dodatniości z · q;
- delta update realizuje dokładnie α S (I - β k kᵀ) + β v kᵀ.

Wszystkie powyższe twierdzenia pozostają niezweryfikowane przez kompilator do czasu clean build.

### 2. Nonlinear primitives

Moduł: AINew/Model/Nonlinear.lean

- ReLU nad dokładnymi liczbami wymiernymi;
- clamp01 do przedziału [0, 1];
- typ Gate z mapą afiniczną i obcięciem wyniku;
- twierdzenia o zakresie wartości bramek.

Clamp jest racjonalnym odpowiednikiem bramki sigmoidowej używanym w formalnym modelu, a nie numeryczną implementacją sigmoid.

### 3. Abstract Machine

Moduł: AINew/Machine/Counter.lean

Odpowiedzialność:
- instrukcje counter machine;
- konfiguracja (label, counters, output);
- deterministyczna semantyka kroku;
- semantyka stopu;
- evaluator ograniczony paliwem dla testów wykonywalnych.

Wprowadzone twierdzenia:
- deterministyczność przejścia;
- brak następnego kroku wtedy i tylko wtedy, gdy aktywna instrukcja to halt;
- rozpoznawanie halt przy zerowym i dodatnim paliwie;
- rozróżnienie fuelExhausted od halted.

Evaluator z ograniczeniem paliwa nie rozstrzyga problemu stopu. Zwrócenie konfiguracji po wyczerpaniu paliwa nie jest dowodem nieskończonego działania.

### 4. Transformer Model

Moduł: AINew/Model/Transformer.lean

Model jest na razie celowo jednowarstwowy, ponieważ taki jest model, dla którego artykuł dowodzi twierdzeń głównych.

Definicje:
- HeadMode: vanilla, normalized, deltaRule;
- AttentionHead: projekcje query/key/value/output i dwie bramki;
- FeedForward: W₂ ReLU(W₁x + b₁) + b₂;
- Layer: skończona rodzina głowic i FFN;
- Transformer: embedding token-only, jedna warstwa, unembedding;
- pamięć recurrent: osobna para (S, z) dla każdej głowicy.

Kontrakt kroku:
1. token jest mapowany przez embedding zależny wyłącznie od tokenu;
2. wszystkie głowice zapisują aktualny token do własnej pamięci;
3. dopiero po wszystkich zapisach wykonywane są odczyty;
4. projekcje WO odczytów są sumowane do residual stream;
5. FFN ReLU jest stosowany z połączeniem residual;
6. unembedding zamienia ostatni residual na logity.

Dla głowic normalized konstrukcja musi osobno wykazać dodatniość normalizatora. Obecna funkcja readout odwzorowuje totalną semantykę ℚ, gdzie odwrotność zera jest zerem; nie traktujemy tego jako dowodu poprawności konstrukcji Route C.

Theorem feed_output_irrelevant stwierdza, że poprzedni residual vector nie wpływa na przetworzenie nowego tokenu. Jest on przechowywany jedynie dla obliczenia logits.

Ograniczenia obecnej implementacji:
- dokładnie jedna warstwa;
- wszystkie głowice w warstwie współdzielą typy wymiarów K i V;
- nie ma positional encoding, layer norm, krótkich konwolucji ani output gate;
- nie ma treningu ani estymacji wag;
- wszystkie obliczenia formalne są dokładne w ℚ.

### 5. Decoder

Moduł: AINew/Model/Decoder.lean

- niepusty prompt jest czytany token po tokenie;
- stop predicate sprawdza ostatni token;
- greedy argmax zachowuje pierwszego kandydata przy remisie;
- token wybrany z logitów zostaje dopisany i przekazany ponownie do modelu;
- licznik output zwiększa się wyłącznie dla wygenerowanych tokenów oznaczonych jako output;
- bounded decoder odróżnia stop od wyczerpania paliwa i przechowuje wygenerowane tokeny.

Dekoder ma już unbounded evaluator zwracający Mathlib Part Nat. Twierdzenie greedyArgmax_eq_of_strictWinner dowodzi, że przy kompletnej liście tokenów ścisły zwycięzca zostaje wybrany deterministycznie. Wykonanie jest jednak niezweryfikowane do czasu clean build.

### 6. Route A — vanilla linear attention

Moduły:
- AINew/Machine/Tokens.lean
- AINew/Simulation/RouteA.lean
- AINew/Simulation/RouteAInvariant.lean

Zaimplementowano:
- tokeny BOS/input/step(label, operation);
- operacje noop/increment/decrement/emit oraz warunek legalności dekrementacji;
- kodowanie label/key/sign w residual stream;
- pojedynczą vanilla attention head z projekcjami WQ/WK/WV/WO;
- dowody projekcji one-hot i signed-value;
- dokładną aktualizację slotu pamięci licznika i odczyt testowanego licznika;
- ReLU zero-test, residual FFN i unembedding;
- ścisły zwycięzca i zgodność logitów z maszyną;
- prompt invariant BOS + n tokenów input;
- reprezentację recurrent state łączącą pamięć i residual.

Dla Route A istnieją teraz twierdzenia run_eq i run_dom, wyprowadzone przez wspólny interfejs StateTransition.Respects. Łączą częściowy wynik transformera z wynikiem maszyny licznikowej. Nie są jeszcze potwierdzone wykonanym buildem Lean.

### 7. Shared Simulation Interface

Moduł: AINew/Simulation/Interface.lean

- SimRel: relacja między pełnym stanem transformera a konfiguracją maszyny;
- Simulates: kontrakt start/feed/decide/stop/output;
- theorem StateTransition.Respects dla zgodności kroku;
- run_eq dla równości częściowych funkcji Part Nat;
- run_dom dla równoważności dziedzin stopu.

Interfejs jest niezależny od Route A i ma być użyty również przez Route B i Route C.

### 8. Counter-Machine Simulation

Trzy niezależne konstrukcje:
- Route A: jawne liczniki w stanie macierzy;
- Route B: dwa heady delta-rule i dowód znaku wartości decyzyjnej;
- Route C: liczniki znormalizowane przez długość sekwencji.

Każda trasa dostarcza relację reprezentacji oraz dowody:
1. poprawności stanu początkowego;
2. poprawności karmienia tokenem/aktualizacji stanu;
3. ścisłej dominacji logitu prawidłowego tokenu;
4. poprawności stop/output.

Wspólna abstrakcja symulacji ma łączyć krok maszyny z dokładnie jednym krokiem dekodera.

### 9. Computability Bridge

Docelowy kompilator:
Nat.Partrec' → structured counter programs → counter machines → transformer.

Konwencja wywołania musi zachowywać argumenty, zapisywać wynik do rejestru wyjściowego i utrzymywać rejestry scratch w stanie wymaganym przez specyfikację. Poprawność ma być dwukierunkowa względem terminacji.

### 10. Audit

Docelowe artefakty:
- niezależny plik challenge z definicjami i twierdzeniami;
- comparator porównujący typy twierdzeń i definicje;
- audyt aksjomatów wszystkich deklaracji;
- kernel replay;
- mutation tests, które muszą odrzucać zmienione twierdzenia;
- raport z wersją toolchain i identyfikatorem źródeł.

## Granica formalna / wykonawcza

Wersja matematyczna działa na dokładnych ℚ. Runtime sprzętowy działa na skończonej precyzji. To dwa różne kontrakty:

| Właściwość | Model formalny | Runtime sprzętowy |
|---|---|---|
| Arytmetyka | dokładna ℚ | FP lub inny ograniczony format |
| Precyzja | rosnąca bez ograniczeń | skończona |
| Pamięć stanu | stała liczba pól, rosnąca precyzja | ograniczona liczba bitów |
| Dowód Turing-complete | po ukończeniu dowodów | nie wynika z twierdzenia |
| Błędy numeryczne | brak zaokrągleń | wymagają analizy |
| Wydajność | konstrukcja teoretyczna | wymaga benchmarków |

Każdy adapter do Qwen/Kimi/DeltaNet i każdy backend GPU/CPU jest rozszerzeniem wymagającym oddzielnych dowodów lub jawnie słabszego kontraktu.
