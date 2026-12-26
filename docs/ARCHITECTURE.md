# Architektura AI-New

## Cel systemu

Zbudować audytowalny silnik obliczeniowy oparty na modelu transformera z liniową uwagą, którego podstawowe własności są zapisane formalnie w Lean 4. System rozdziela model matematyczny, maszynę abstrakcyjną, symulację, dekoder, warstwę wykonawczą i audyt.

Nie utożsamia się uniwersalności obliczeniowej z jakością modelu językowego ani z AGI.

## Warstwy

### 1. Mathematical Core

Odpowiedzialność:
- typy wektorów i macierzy nad ℚ;
- dokładny iloczyn skalarny i iloczyn zewnętrzny;
- pamięć liniowej uwagi (S, z);
- zapis i odczyt vanilla/normalized;
- aktualizacja delta-rule.

Niezmienniki:
- pamięć początkowa jest zerowa;
- S' = S + v kᵀ dla vanilla/normalized;
- normalizator w konstrukcji Route C jest dodatni po odczytaniu BOS;
- delta update realizuje dokładnie α S (I - β k kᵀ) + β v kᵀ.

### 2. Abstract Machine

Odpowiedzialność:
- instrukcje counter machine;
- konfiguracja (label, counters, output);
- deterministyczna semantyka kroku;
- semantyka stopu;
- evaluator ograniczony paliwem dla testów wykonywalnych.

Evaluator z ograniczeniem paliwa nie może rozstrzygać nierozstrzygalności problemu stopu. Zwrócenie konfiguracji po wyczerpaniu paliwa nie jest dowodem nieskończonego działania.

### 3. Transformer Model

Docelowe moduły:
- embedding tokenów;
- heady i pamięci;
- warstwa residual + feed-forward ReLU;
- projekcja logits;
- przejście rekurencyjne token-po-tokenie;
- deterministyczne greedy decoding ze stałym porządkiem tie-break.

Warstwa musi formalnie dowodzić, że poprzedni wektor residual nie jest przekazywany do kolejnego kroku jako ukryty kanał pamięci. Między krokami przechodzą tylko stan pamięci i token.

### 4. Counter-Machine Simulation

Trzy niezależne konstrukcje:
- Route A: jawne liczniki w stanie macierzy;
- Route B: dwa heady delta-rule i dowód znaku wartości decyzyjnej;
- Route C: liczniki znormalizowane przez długość sekwencji.

Każda trasa dostarcza relację reprezentacji oraz dowody:
1. poprawności stanu początkowego;
2. poprawności karmienia tokenem/aktualizacji stanu;
3. ścisłej dominacji logitu prawidłowego tokenu;
4. poprawności stop/output.

Wspólna abstrakcja symulacji łączy krok maszyny z jednym krokiem dekodera.

### 5. Computability Bridge

Docelowy kompilator:
Nat.Partrec' → structured counter programs → counter machines → transformer.

Konwencja wywołania musi zachowywać argumenty, zapisywać wynik do rejestru wyjściowego i utrzymywać rejestry scratch w stanie wymaganym przez specyfikację. Poprawność ma być dwukierunkowa względem terminacji.

### 6. Decoder

- wejście niepuste: BOS + unary input;
- greedy argmax nad skończonym słownikiem;
- jedno wygenerowanie tokenu na krok maszyny;
- liczenie tokenów output;
- zatrzymanie wyłącznie na określonych tokenach stop.

Nie wolno wykonywać dodatkowej logiki poza modelem, która ukrywałaby obliczenia nieujęte w formalizacji.

### 7. Audit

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
| Dowód Turing-complete | tak, po ukończeniu dowodów | nie wynika z twierdzenia |
| Błędy numeryczne | brak zaokrągleń | wymagają analizy |
| Wydajność | konstrukcja teoretyczna | wymaga benchmarków |

Każdy adapter do Qwen/Kimi/DeltaNet i każdy backend GPU/CPU jest rozszerzeniem wymagającym oddzielnych dowodów lub jawnie słabszego kontraktu.

## Stan implementacji

Na starcie repozytorium zawiera prymitywy dokładnej liniowej uwagi, semantykę maszyny licznikowej i podstawowe sanity checks. Pełny transformer, trzy kompilatory tras, most do Nat.Partrec' oraz audyt challenge pozostają kolejnymi etapami roadmapy.
