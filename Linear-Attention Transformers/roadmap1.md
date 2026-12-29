# AI-New — Roadmap 1

**Dokument wykonawczy:** kolejność prac od aktualnego stanu repozytorium do formalnie zweryfikowanego wyniku i oddzielnego runtime eksperymentalnego.  
**Repozytorium:** `mojealterego/AI-New`  
**Gałąź docelowa:** `main`  
**Język formalizacji:** Lean 4  
**Przypięty toolchain:** `leanprover/lean4:v4.33.0`  
**Przypięta zależność:** Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`  
**Stan odniesienia:** commit `70e780f2d4e1d3a1551f3734b8ddf8c297994a62` (27 grudnia 2026).

---

## 1. Cel i zasady wykonania

Celem AI-New jest stworzenie niezależnej, odtwarzalnej formalizacji konstrukcji z pracy *Linear-Attention Transformers Are Turing Complete: A Machine-Checked Proof in Lean 4* (arXiv:2612.39772v1), a następnie zbadanie granic jej praktycznej realizacji.

Projekt ma dwa odrębne produkty:

1. **Warstwa formalna exact-ℚ** — definicje, konstrukcje i twierdzenia sprawdzane przez kernel Lean.
2. **Warstwa eksperymentalna finite-precision** — niezależny runtime, symulacje błędów numerycznych i benchmarki. Nie dziedziczy twierdzeń o zupełności Turinga z modelu exact-ℚ.

### Nienaruszalne reguły

- Pracować na istniejącej gałęzi `main`. Nie tworzyć gałęzi roboczych i nie usuwać istniejących plików.
- Przed zmianą pliku odczytać jego aktualną zawartość z repozytorium; aktualizować na podstawie bieżącego SHA.
- Zachować przypięte wersje Lean i Mathlib. Zmiana zależności wymaga osobnego uzasadnienia i ponownego pełnego builda.
- Nie kopiować kodu z repozytorium referencyjnego, które nie ma wykrytej licencji. Własne implementacje i dowody rozwijać niezależnie, z zachowaniem atrybucji pracy naukowej.
- Zakaz `sorry`, nowych aksjomatów projektowych, `unsafe`, niekontrolowanego `partial` i ukrywania założeń w proof-critical scope.
- Nie uznawać obecności pliku, opisu, przykładu ani zielonego statusu CI za dowód poprawności matematycznej.
- Każde twierdzenie musi zostać elaborowane i zaakceptowane przez kernel Lean w przypiętym środowisku.
- Odróżniać: **SOURCE-READY** (kod źródłowy istnieje), **BUILD-PASS** (clean build przechodzi), **PROOF-PASS** (wymagane twierdzenia i audyt przechodzą), **EXPERIMENT-PASS** (wynik pomiaru odtworzony). Tylko ostatnie trzy statusy mogą zamknąć odpowiednią bramkę.
- Nie przedstawiać wyczerpania paliwa jako dowodu niekończenia obliczenia.
- Każdy etap kończyć raportem: zmienione pliki, SHA commitów, polecenia, wyniki, niezaliczone testy i pozostałe ryzyka.

## 2. Stan wejściowy

### 2.1 Elementy obecne w repozytorium

| Obszar | Stan źródłowy | Co pozostaje do wykazania |
|---|---|---|
| Exact-rational core | `AINew/Model/LinearAttention.lean` zawiera wektory i macierze nad ℚ, odczyty i zapisy oraz wybrane lematy | Clean build, testy własnościowe i niezależny ewaluator |
| Maszyna licznikowa | `AINew/Machine/Counter.lean` i `Tokens.lean` | Pełny zestaw maszyn regresyjnych i kernel-check |
| Transformer/dekoder | `AINew/Model/Transformer.lean`, `Decoder.lean`, `Nonlinear.lean` | Clean build i regresje end-to-end |
| Route A | `AINew/Simulation/RouteA.lean`, `RouteAInvariant.lean` | Kernel-check całego łańcucha symulacji |
| Wspólny kontrakt | `AINew/Simulation/Interface.lean` | Build i integracja wszystkich trzech tras |
| Route B | `AINew/Simulation/RouteB.lean`, `RouteBInvariant.lean` | Kernel-check, uzupełnienie i uruchomienie macierzy testów |
| Route C | Brak kompletnej implementacji trasy | Cała konstrukcja, inwariant i integracja |
| Testy | `AINew/Tests/` zawiera przykłady Core, Decoder, Route A i Route B | Uruchomienie wszystkich przykładów oraz rozszerzenie testów własnościowych |
| Reprodukowalność | `lakefile.toml`, `lean-toolchain`, `scripts/verify.sh` | Rzeczywiste wykonanie w środowisku z Lean/Lake |
| Audyt formalny | Nie ma kompletnego niezależnego audytora | Axiom/sorry audit, replay, mutation tests |
| Runtime numeryczny | Niezaimplementowany | Oddzielna implementacja i eksperymenty |

**Ważne:** powyższy stan oznacza obecność kodu źródłowego na wskazanym commicie. Nie oznacza, że pliki przeszły kompilację Lean. Ostatni dostępny raport weryfikacji wyraźnie wskazuje, że Lean/Lake nie zostały uruchomione w ówczesnym środowisku.

### 2.2 Kluczowe pliki

- `AINew.lean` — agreguje moduły i testy.
- `AINew/Model/LinearAttention.lean` — podstawowe operacje matematyczne.
- `AINew/Machine/Counter.lean`, `AINew/Machine/Tokens.lean` — semantyka maszyny i tokenów.
- `AINew/Model/Transformer.lean`, `AINew/Model/Decoder.lean` — model i dekoder.
- `AINew/Simulation/Interface.lean` — wspólny kontrakt symulacji.
- `AINew/Simulation/RouteA.lean`, `RouteAInvariant.lean` — Route A.
- `AINew/Simulation/RouteB.lean`, `RouteBInvariant.lean` — Route B.
- `AINew/Tests/` — przykłady i regresje.
- `docs/ROADMAP.md` — pierwotna mapa bramek.
- `docs/VERIFICATION_STATUS.md` — historia dowodów wykonania i ograniczeń środowiska.

---

## 3. Zależności i kolejność realizacji

Nie rozpoczynać dowodów twierdzeń głównych, zanim nie przejdą zależne bramki.

```text
P0 Reprodukowalny build i inwentaryzacja
 |
 v
P1 Exact-ℚ core + semantyka maszyny + transformer/dekoder
 |
 v
P2 Route A: pełny proof i audyt kernelowy
 |
 v
P3 Route B: pełny proof i audyt kernelowy
 |
 v
P4 Route C: konstrukcja + inwariant + proof
 |
 v
P5 Wspólny kontrakt dla A/B/C
 |
 v
P6 Minsky bridge i kompilacja funkcji częściowo rekurencyjnych
 |
 v
P7 Główne twierdzenia i nierozstrzygalność stopu
 |
 v
P8 Niezależny audyt formalny i mutation testing
 |
 +------------------------------+
 |                              |
 v                              v
P9 Runtime finite-precision     P10 Adaptery architektur
 |                              |
 +---------------+--------------+
                 v
        P11 Benchmarki i wydanie
```

Runtime i adaptery mogą być rozwijane po ustabilizowaniu kontraktów formalnych, ale nie mogą blokować ani osłabiać dowodów exact-ℚ.

---

## 4. Plan wykonawczy

## P0 — Reprodukowalność, integralność i baseline

**Priorytet:** krytyczny  
**Status wejściowy:** SOURCE-READY / BUILD-NOT-VERIFIED

### Zadania

1. Odczytać aktualny HEAD, drzewo plików, manifest zależności i wszystkie importy.
2. Sprawdzić zgodność `lean-toolchain`, `lakefile.toml` i wersji Mathlib.
3. Uruchomić `sh scripts/verify.sh` oraz niezależnie `lake exe cache get` i `lake build`.
4. Wykonać build w czystym środowisku, nie opierając się wyłącznie na lokalnym cache.
5. Zapisać logi stdout/stderr, wersje narzędzi, identyfikator commit i czas wykonania.
6. Zweryfikować kompletność importów z `AINew.lean`; żaden test nie może pozostawać poza domyślnym targetem bez uzasadnienia.
7. Dodać skrypt audytowy, który wykrywa niedozwolone konstrukcje proof-critical (`sorry`, `admit`, nowe `axiom`, `unsafe`, `partial`, `opaque`) i raportuje trafienia wraz z plikami oraz liniami.

### Kryteria akceptacji

- [ ] Pinned Lean 4.33.0 uruchamia się bez zmiany toolchainu.
- [ ] Mathlib rozwiązuje się do przypiętego commita.
- [ ] Clean `lake build` kończy się kodem 0.
- [ ] Wszystkie moduły i przykłady są objęte targetem.
- [ ] Raport reprodukowalności jest zapisany i zawiera dokładne polecenia oraz wyniki.
- [ ] Audyt źródeł nie znajduje niedozwolonych skrótów w proof-critical scope albo wszystkie wyjątki mają formalnie uzasadniony zakres i nie są częścią dowodów projektu.

**Niepowodzenie:** poprawiać błędy elaboracji i zależności przed dodawaniem kolejnych twierdzeń. Nie omijać błędów wyłączeniem modułu z importów.

## P1 — Domknięcie matematycznego rdzenia i semantyki

**Priorytet:** krytyczny  
**Status wejściowy:** SOURCE-READY / BUILD-NOT-VERIFIED

### Zadania

1. Sformalizować kontrakty wymiarów i skończoności dla wektorów oraz macierzy nad ℚ.
2. Zweryfikować równoważność zapisu rekurencyjnego i równoległego.
3. Zweryfikować aktualizację normalizatora i przypadki zerowego mianownika.
4. Zachować jawny warunek dodatniości dla normalizowanego odczytu; nie wykorzystywać własności całkowitego odwrotnego w ℚ jako substytutu dowodu niezerowości.
5. Dokończyć testy semantyki increment, zero/decrement, emit, halt, legalności operacji i deterministyczności kroku.
6. Dodać maszyny testowe: identity, double, dodawanie, natychmiastowy halt oraz maszynę z przebiegiem przekraczającym limit paliwa.
7. Utrzymać rozróżnienie między rzeczywistym zatrzymaniem, wynikiem częściowym i wyczerpaniem paliwa.
8. Zweryfikować deterministyczność greedy argmax oraz porządek rozstrzygania remisów.

### Kryteria akceptacji

- [ ] Wszystkie definicje i lematy przechodzą kernel Lean.
- [ ] Testy przypadków granicznych obejmują puste dane, wymiar 1, wartości ujemne tam, gdzie dozwolone, oraz zerowe wektory.
- [ ] Testy semantyki nie utożsamiają fuel exhaustion z diverging.
- [ ] Maszyny regresyjne mają jawne oczekiwane wyniki i status zakończenia.
- [ ] Nie ma niejawnego założenia o dodatnim normalizatorze.

## P2 — Route A: vanilla linear attention

**Priorytet:** krytyczny  
**Status wejściowy:** SOURCE-READY / BUILD-NOT-VERIFIED

### Zadania

1. Przejść wszystkie elementy konstrukcji Route A od token embedding po unembedding.
2. Sprawdzić projekcje WK/WV/WQ i aktualizację RAM-slotu.
3. Sprawdzić odczyt licznika i FFN zero-test.
4. Zweryfikować ścisłego zwycięzcę logitów dla każdego legalnego następnego kroku.
5. Zweryfikować inwariant promptu BOS + unary input.
6. Zweryfikować zgodność jednego kroku transformera z krokiem maszyny.
7. Zweryfikować połączenie z `StateTransition.Respects`, `run_eq` oraz `run_dom`.
8. Dodać testy dla wszystkich rodzajów operacji i dla wielu liczników, nie tylko przykładu double.

### Kryteria akceptacji

- [ ] Wszystkie twierdzenia Route A elaborują się i przechodzą kernel.
- [ ] Pełna symulacja obejmuje start, feed, decyzję, stop i output.
- [ ] `run_eq` i `run_dom` są sprawdzone w testach regresyjnych.
- [ ] Testy obejmują legalny decrement, zero-test, emit i halt.
- [ ] Brak założeń specyficznych dla jednej maszyny w ogólnym twierdzeniu.

## P3 — Route B: delta rule

**Priorytet:** wysoki  
**Status wejściowy:** SOURCE-READY / BUILD-NOT-VERIFIED

### Zadania

1. Zweryfikować dwa niezależne heady: up i down.
2. Potwierdzić równania slotów:
   - up: `$u_a = 1 - 2^{-a}# AI-New — Roadmap 1

**Dokument wykonawczy:** kolejność prac od aktualnego stanu repozytorium do formalnie zweryfikowanego wyniku i oddzielnego runtime eksperymentalnego.  
**Repozytorium:** `mojealterego/AI-New`  
**Gałąź docelowa:** `main`  
**Język formalizacji:** Lean 4  
**Przypięty toolchain:** `leanprover/lean4:v4.33.0`  
**Przypięta zależność:** Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`  
**Stan odniesienia:** commit `70e780f2d4e1d3a1551f3734b8ddf8c297994a62` (27 grudnia 2026).

---

## 1. Cel i zasady wykonania

Celem AI-New jest stworzenie niezależnej, odtwarzalnej formalizacji konstrukcji z pracy *Linear-Attention Transformers Are Turing Complete: A Machine-Checked Proof in Lean 4* (arXiv:2612.39772v1), a następnie zbadanie granic jej praktycznej realizacji.

Projekt ma dwa odrębne produkty:

1. **Warstwa formalna exact-ℚ** — definicje, konstrukcje i twierdzenia sprawdzane przez kernel Lean.
2. **Warstwa eksperymentalna finite-precision** — niezależny runtime, symulacje błędów numerycznych i benchmarki. Nie dziedziczy twierdzeń o zupełności Turinga z modelu exact-ℚ.

### Nienaruszalne reguły

- Pracować na istniejącej gałęzi `main`. Nie tworzyć gałęzi roboczych i nie usuwać istniejących plików.
- Przed zmianą pliku odczytać jego aktualną zawartość z repozytorium; aktualizować na podstawie bieżącego SHA.
- Zachować przypięte wersje Lean i Mathlib. Zmiana zależności wymaga osobnego uzasadnienia i ponownego pełnego builda.
- Nie kopiować kodu z repozytorium referencyjnego, które nie ma wykrytej licencji. Własne implementacje i dowody rozwijać niezależnie, z zachowaniem atrybucji pracy naukowej.
- Zakaz `sorry`, nowych aksjomatów projektowych, `unsafe`, niekontrolowanego `partial` i ukrywania założeń w proof-critical scope.
- Nie uznawać obecności pliku, opisu, przykładu ani zielonego statusu CI za dowód poprawności matematycznej.
- Każde twierdzenie musi zostać elaborowane i zaakceptowane przez kernel Lean w przypiętym środowisku.
- Odróżniać: **SOURCE-READY** (kod źródłowy istnieje), **BUILD-PASS** (clean build przechodzi), **PROOF-PASS** (wymagane twierdzenia i audyt przechodzą), **EXPERIMENT-PASS** (wynik pomiaru odtworzony). Tylko ostatnie trzy statusy mogą zamknąć odpowiednią bramkę.
- Nie przedstawiać wyczerpania paliwa jako dowodu niekończenia obliczenia.
- Każdy etap kończyć raportem: zmienione pliki, SHA commitów, polecenia, wyniki, niezaliczone testy i pozostałe ryzyka.

## 2. Stan wejściowy

### 2.1 Elementy obecne w repozytorium

| Obszar | Stan źródłowy | Co pozostaje do wykazania |
|---|---|---|
| Exact-rational core | `AINew/Model/LinearAttention.lean` zawiera wektory i macierze nad ℚ, odczyty i zapisy oraz wybrane lematy | Clean build, testy własnościowe i niezależny ewaluator |
| Maszyna licznikowa | `AINew/Machine/Counter.lean` i `Tokens.lean` | Pełny zestaw maszyn regresyjnych i kernel-check |
| Transformer/dekoder | `AINew/Model/Transformer.lean`, `Decoder.lean`, `Nonlinear.lean` | Clean build i regresje end-to-end |
| Route A | `AINew/Simulation/RouteA.lean`, `RouteAInvariant.lean` | Kernel-check całego łańcucha symulacji |
| Wspólny kontrakt | `AINew/Simulation/Interface.lean` | Build i integracja wszystkich trzech tras |
| Route B | `AINew/Simulation/RouteB.lean`, `RouteBInvariant.lean` | Kernel-check, uzupełnienie i uruchomienie macierzy testów |
| Route C | Brak kompletnej implementacji trasy | Cała konstrukcja, inwariant i integracja |
| Testy | `AINew/Tests/` zawiera przykłady Core, Decoder, Route A i Route B | Uruchomienie wszystkich przykładów oraz rozszerzenie testów własnościowych |
| Reprodukowalność | `lakefile.toml`, `lean-toolchain`, `scripts/verify.sh` | Rzeczywiste wykonanie w środowisku z Lean/Lake |
| Audyt formalny | Nie ma kompletnego niezależnego audytora | Axiom/sorry audit, replay, mutation tests |
| Runtime numeryczny | Niezaimplementowany | Oddzielna implementacja i eksperymenty |

**Ważne:** powyższy stan oznacza obecność kodu źródłowego na wskazanym commicie. Nie oznacza, że pliki przeszły kompilację Lean. Ostatni dostępny raport weryfikacji wyraźnie wskazuje, że Lean/Lake nie zostały uruchomione w ówczesnym środowisku.

### 2.2 Kluczowe pliki

- `AINew.lean` — agreguje moduły i testy.
- `AINew/Model/LinearAttention.lean` — podstawowe operacje matematyczne.
- `AINew/Machine/Counter.lean`, `AINew/Machine/Tokens.lean` — semantyka maszyny i tokenów.
- `AINew/Model/Transformer.lean`, `AINew/Model/Decoder.lean` — model i dekoder.
- `AINew/Simulation/Interface.lean` — wspólny kontrakt symulacji.
- `AINew/Simulation/RouteA.lean`, `RouteAInvariant.lean` — Route A.
- `AINew/Simulation/RouteB.lean`, `RouteBInvariant.lean` — Route B.
- `AINew/Tests/` — przykłady i regresje.
- `docs/ROADMAP.md` — pierwotna mapa bramek.
- `docs/VERIFICATION_STATUS.md` — historia dowodów wykonania i ograniczeń środowiska.

---

## 3. Zależności i kolejność realizacji

Nie rozpoczynać dowodów twierdzeń głównych, zanim nie przejdą zależne bramki.

```text
P0 Reprodukowalny build i inwentaryzacja
 |
 v
P1 Exact-ℚ core + semantyka maszyny + transformer/dekoder
 |
 v
P2 Route A: pełny proof i audyt kernelowy
 |
 v
P3 Route B: pełny proof i audyt kernelowy
 |
 v
P4 Route C: konstrukcja + inwariant + proof
 |
 v
P5 Wspólny kontrakt dla A/B/C
 |
 v
P6 Minsky bridge i kompilacja funkcji częściowo rekurencyjnych
 |
 v
P7 Główne twierdzenia i nierozstrzygalność stopu
 |
 v
P8 Niezależny audyt formalny i mutation testing
 |
 +------------------------------+
 |                              |
 v                              v
P9 Runtime finite-precision     P10 Adaptery architektur
 |                              |
 +---------------+--------------+
                 v
        P11 Benchmarki i wydanie
```

Runtime i adaptery mogą być rozwijane po ustabilizowaniu kontraktów formalnych, ale nie mogą blokować ani osłabiać dowodów exact-ℚ.

---

## 4. Plan wykonawczy

## P0 — Reprodukowalność, integralność i baseline

**Priorytet:** krytyczny  
**Status wejściowy:** SOURCE-READY / BUILD-NOT-VERIFIED

### Zadania

1. Odczytać aktualny HEAD, drzewo plików, manifest zależności i wszystkie importy.
2. Sprawdzić zgodność `lean-toolchain`, `lakefile.toml` i wersji Mathlib.
3. Uruchomić `sh scripts/verify.sh` oraz niezależnie `lake exe cache get` i `lake build`.
4. Wykonać build w czystym środowisku, nie opierając się wyłącznie na lokalnym cache.
5. Zapisać logi stdout/stderr, wersje narzędzi, identyfikator commit i czas wykonania.
6. Zweryfikować kompletność importów z `AINew.lean`; żaden test nie może pozostawać poza domyślnym targetem bez uzasadnienia.
7. Dodać skrypt audytowy, który wykrywa niedozwolone konstrukcje proof-critical (`sorry`, `admit`, nowe `axiom`, `unsafe`, `partial`, `opaque`) i raportuje trafienia wraz z plikami oraz liniami.

### Kryteria akceptacji

- [ ] Pinned Lean 4.33.0 uruchamia się bez zmiany toolchainu.
- [ ] Mathlib rozwiązuje się do przypiętego commita.
- [ ] Clean `lake build` kończy się kodem 0.
- [ ] Wszystkie moduły i przykłady są objęte targetem.
- [ ] Raport reprodukowalności jest zapisany i zawiera dokładne polecenia oraz wyniki.
- [ ] Audyt źródeł nie znajduje niedozwolonych skrótów w proof-critical scope albo wszystkie wyjątki mają formalnie uzasadniony zakres i nie są częścią dowodów projektu.

**Niepowodzenie:** poprawiać błędy elaboracji i zależności przed dodawaniem kolejnych twierdzeń. Nie omijać błędów wyłączeniem modułu z importów.

## P1 — Domknięcie matematycznego rdzenia i semantyki

**Priorytet:** krytyczny  
**Status wejściowy:** SOURCE-READY / BUILD-NOT-VERIFIED

### Zadania

1. Sformalizować kontrakty wymiarów i skończoności dla wektorów oraz macierzy nad ℚ.
2. Zweryfikować równoważność zapisu rekurencyjnego i równoległego.
3. Zweryfikować aktualizację normalizatora i przypadki zerowego mianownika.
4. Zachować jawny warunek dodatniości dla normalizowanego odczytu; nie wykorzystywać własności całkowitego odwrotnego w ℚ jako substytutu dowodu niezerowości.
5. Dokończyć testy semantyki increment, zero/decrement, emit, halt, legalności operacji i deterministyczności kroku.
6. Dodać maszyny testowe: identity, double, dodawanie, natychmiastowy halt oraz maszynę z przebiegiem przekraczającym limit paliwa.
7. Utrzymać rozróżnienie między rzeczywistym zatrzymaniem, wynikiem częściowym i wyczerpaniem paliwa.
8. Zweryfikować deterministyczność greedy argmax oraz porządek rozstrzygania remisów.

### Kryteria akceptacji

- [ ] Wszystkie definicje i lematy przechodzą kernel Lean.
- [ ] Testy przypadków granicznych obejmują puste dane, wymiar 1, wartości ujemne tam, gdzie dozwolone, oraz zerowe wektory.
- [ ] Testy semantyki nie utożsamiają fuel exhaustion z diverging.
- [ ] Maszyny regresyjne mają jawne oczekiwane wyniki i status zakończenia.
- [ ] Nie ma niejawnego założenia o dodatnim normalizatorze.

## P2 — Route A: vanilla linear attention

**Priorytet:** krytyczny  
**Status wejściowy:** SOURCE-READY / BUILD-NOT-VERIFIED

### Zadania

1. Przejść wszystkie elementy konstrukcji Route A od token embedding po unembedding.
2. Sprawdzić projekcje WK/WV/WQ i aktualizację RAM-slotu.
3. Sprawdzić odczyt licznika i FFN zero-test.
4. Zweryfikować ścisłego zwycięzcę logitów dla każdego legalnego następnego kroku.
5. Zweryfikować inwariant promptu BOS + unary input.
6. Zweryfikować zgodność jednego kroku transformera z krokiem maszyny.
7. Zweryfikować połączenie z `StateTransition.Respects`, `run_eq` oraz `run_dom`.
8. Dodać testy dla wszystkich rodzajów operacji i dla wielu liczników, nie tylko przykładu double.

### Kryteria akceptacji

- [ ] Wszystkie twierdzenia Route A elaborują się i przechodzą kernel.
- [ ] Pełna symulacja obejmuje start, feed, decyzję, stop i output.
- [ ] `run_eq` i `run_dom` są sprawdzone w testach regresyjnych.
- [ ] Testy obejmują legalny decrement, zero-test, emit i halt.
- [ ] Brak założeń specyficznych dla jednej maszyny w ogólnym twierdzeniu.

## P3 — Route B: delta rule

**Priorytet:** wysoki  
**Status wejściowy:** SOURCE-READY / BUILD-NOT-VERIFIED

### Zadania

1. Zweryfikować dwa niezależne heady: up i down.
2. Potwierdzić równania slotów:
   ,
   - down: `$d_b = 1 - 2^{-b}# AI-New — Roadmap 1

**Dokument wykonawczy:** kolejność prac od aktualnego stanu repozytorium do formalnie zweryfikowanego wyniku i oddzielnego runtime eksperymentalnego.  
**Repozytorium:** `mojealterego/AI-New`  
**Gałąź docelowa:** `main`  
**Język formalizacji:** Lean 4  
**Przypięty toolchain:** `leanprover/lean4:v4.33.0`  
**Przypięta zależność:** Mathlib `db584cd6d46c92f209a44c0f1c829460d327499d`  
**Stan odniesienia:** commit `70e780f2d4e1d3a1551f3734b8ddf8c297994a62` (27 grudnia 2026).

---

## 1. Cel i zasady wykonania

Celem AI-New jest stworzenie niezależnej, odtwarzalnej formalizacji konstrukcji z pracy *Linear-Attention Transformers Are Turing Complete: A Machine-Checked Proof in Lean 4* (arXiv:2612.39772v1), a następnie zbadanie granic jej praktycznej realizacji.

Projekt ma dwa odrębne produkty:

1. **Warstwa formalna exact-ℚ** — definicje, konstrukcje i twierdzenia sprawdzane przez kernel Lean.
2. **Warstwa eksperymentalna finite-precision** — niezależny runtime, symulacje błędów numerycznych i benchmarki. Nie dziedziczy twierdzeń o zupełności Turinga z modelu exact-ℚ.

### Nienaruszalne reguły

- Pracować na istniejącej gałęzi `main`. Nie tworzyć gałęzi roboczych i nie usuwać istniejących plików.
- Przed zmianą pliku odczytać jego aktualną zawartość z repozytorium; aktualizować na podstawie bieżącego SHA.
- Zachować przypięte wersje Lean i Mathlib. Zmiana zależności wymaga osobnego uzasadnienia i ponownego pełnego builda.
- Nie kopiować kodu z repozytorium referencyjnego, które nie ma wykrytej licencji. Własne implementacje i dowody rozwijać niezależnie, z zachowaniem atrybucji pracy naukowej.
- Zakaz `sorry`, nowych aksjomatów projektowych, `unsafe`, niekontrolowanego `partial` i ukrywania założeń w proof-critical scope.
- Nie uznawać obecności pliku, opisu, przykładu ani zielonego statusu CI za dowód poprawności matematycznej.
- Każde twierdzenie musi zostać elaborowane i zaakceptowane przez kernel Lean w przypiętym środowisku.
- Odróżniać: **SOURCE-READY** (kod źródłowy istnieje), **BUILD-PASS** (clean build przechodzi), **PROOF-PASS** (wymagane twierdzenia i audyt przechodzą), **EXPERIMENT-PASS** (wynik pomiaru odtworzony). Tylko ostatnie trzy statusy mogą zamknąć odpowiednią bramkę.
- Nie przedstawiać wyczerpania paliwa jako dowodu niekończenia obliczenia.
- Każdy etap kończyć raportem: zmienione pliki, SHA commitów, polecenia, wyniki, niezaliczone testy i pozostałe ryzyka.

## 2. Stan wejściowy

### 2.1 Elementy obecne w repozytorium

| Obszar | Stan źródłowy | Co pozostaje do wykazania |
|---|---|---|
| Exact-rational core | `AINew/Model/LinearAttention.lean` zawiera wektory i macierze nad ℚ, odczyty i zapisy oraz wybrane lematy | Clean build, testy własnościowe i niezależny ewaluator |
| Maszyna licznikowa | `AINew/Machine/Counter.lean` i `Tokens.lean` | Pełny zestaw maszyn regresyjnych i kernel-check |
| Transformer/dekoder | `AINew/Model/Transformer.lean`, `Decoder.lean`, `Nonlinear.lean` | Clean build i regresje end-to-end |
| Route A | `AINew/Simulation/RouteA.lean`, `RouteAInvariant.lean` | Kernel-check całego łańcucha symulacji |
| Wspólny kontrakt | `AINew/Simulation/Interface.lean` | Build i integracja wszystkich trzech tras |
| Route B | `AINew/Simulation/RouteB.lean`, `RouteBInvariant.lean` | Kernel-check, uzupełnienie i uruchomienie macierzy testów |
| Route C | Brak kompletnej implementacji trasy | Cała konstrukcja, inwariant i integracja |
| Testy | `AINew/Tests/` zawiera przykłady Core, Decoder, Route A i Route B | Uruchomienie wszystkich przykładów oraz rozszerzenie testów własnościowych |
| Reprodukowalność | `lakefile.toml`, `lean-toolchain`, `scripts/verify.sh` | Rzeczywiste wykonanie w środowisku z Lean/Lake |
| Audyt formalny | Nie ma kompletnego niezależnego audytora | Axiom/sorry audit, replay, mutation tests |
| Runtime numeryczny | Niezaimplementowany | Oddzielna implementacja i eksperymenty |

**Ważne:** powyższy stan oznacza obecność kodu źródłowego na wskazanym commicie. Nie oznacza, że pliki przeszły kompilację Lean. Ostatni dostępny raport weryfikacji wyraźnie wskazuje, że Lean/Lake nie zostały uruchomione w ówczesnym środowisku.

### 2.2 Kluczowe pliki

- `AINew.lean` — agreguje moduły i testy.
- `AINew/Model/LinearAttention.lean` — podstawowe operacje matematyczne.
- `AINew/Machine/Counter.lean`, `AINew/Machine/Tokens.lean` — semantyka maszyny i tokenów.
- `AINew/Model/Transformer.lean`, `AINew/Model/Decoder.lean` — model i dekoder.
- `AINew/Simulation/Interface.lean` — wspólny kontrakt symulacji.
- `AINew/Simulation/RouteA.lean`, `RouteAInvariant.lean` — Route A.
- `AINew/Simulation/RouteB.lean`, `RouteBInvariant.lean` — Route B.
- `AINew/Tests/` — przykłady i regresje.
- `docs/ROADMAP.md` — pierwotna mapa bramek.
- `docs/VERIFICATION_STATUS.md` — historia dowodów wykonania i ograniczeń środowiska.

---

## 3. Zależności i kolejność realizacji

Nie rozpoczynać dowodów twierdzeń głównych, zanim nie przejdą zależne bramki.

```text
P0 Reprodukowalny build i inwentaryzacja
 |
 v
P1 Exact-ℚ core + semantyka maszyny + transformer/dekoder
 |
 v
P2 Route A: pełny proof i audyt kernelowy
 |
 v
P3 Route B: pełny proof i audyt kernelowy
 |
 v
P4 Route C: konstrukcja + inwariant + proof
 |
 v
P5 Wspólny kontrakt dla A/B/C
 |
 v
P6 Minsky bridge i kompilacja funkcji częściowo rekurencyjnych
 |
 v
P7 Główne twierdzenia i nierozstrzygalność stopu
 |
 v
P8 Niezależny audyt formalny i mutation testing
 |
 +------------------------------+
 |                              |
 v                              v
P9 Runtime finite-precision     P10 Adaptery architektur
 |                              |
 +---------------+--------------+
                 v
        P11 Benchmarki i wydanie
```

Runtime i adaptery mogą być rozwijane po ustabilizowaniu kontraktów formalnych, ale nie mogą blokować ani osłabiać dowodów exact-ℚ.

---

## 4. Plan wykonawczy

## P0 — Reprodukowalność, integralność i baseline

**Priorytet:** krytyczny  
**Status wejściowy:** SOURCE-READY / BUILD-NOT-VERIFIED

### Zadania

1. Odczytać aktualny HEAD, drzewo plików, manifest zależności i wszystkie importy.
2. Sprawdzić zgodność `lean-toolchain`, `lakefile.toml` i wersji Mathlib.
3. Uruchomić `sh scripts/verify.sh` oraz niezależnie `lake exe cache get` i `lake build`.
4. Wykonać build w czystym środowisku, nie opierając się wyłącznie na lokalnym cache.
5. Zapisać logi stdout/stderr, wersje narzędzi, identyfikator commit i czas wykonania.
6. Zweryfikować kompletność importów z `AINew.lean`; żaden test nie może pozostawać poza domyślnym targetem bez uzasadnienia.
7. Dodać skrypt audytowy, który wykrywa niedozwolone konstrukcje proof-critical (`sorry`, `admit`, nowe `axiom`, `unsafe`, `partial`, `opaque`) i raportuje trafienia wraz z plikami oraz liniami.

### Kryteria akceptacji

- [ ] Pinned Lean 4.33.0 uruchamia się bez zmiany toolchainu.
- [ ] Mathlib rozwiązuje się do przypiętego commita.
- [ ] Clean `lake build` kończy się kodem 0.
- [ ] Wszystkie moduły i przykłady są objęte targetem.
- [ ] Raport reprodukowalności jest zapisany i zawiera dokładne polecenia oraz wyniki.
- [ ] Audyt źródeł nie znajduje niedozwolonych skrótów w proof-critical scope albo wszystkie wyjątki mają formalnie uzasadniony zakres i nie są częścią dowodów projektu.

**Niepowodzenie:** poprawiać błędy elaboracji i zależności przed dodawaniem kolejnych twierdzeń. Nie omijać błędów wyłączeniem modułu z importów.

## P1 — Domknięcie matematycznego rdzenia i semantyki

**Priorytet:** krytyczny  
**Status wejściowy:** SOURCE-READY / BUILD-NOT-VERIFIED

### Zadania

1. Sformalizować kontrakty wymiarów i skończoności dla wektorów oraz macierzy nad ℚ.
2. Zweryfikować równoważność zapisu rekurencyjnego i równoległego.
3. Zweryfikować aktualizację normalizatora i przypadki zerowego mianownika.
4. Zachować jawny warunek dodatniości dla normalizowanego odczytu; nie wykorzystywać własności całkowitego odwrotnego w ℚ jako substytutu dowodu niezerowości.
5. Dokończyć testy semantyki increment, zero/decrement, emit, halt, legalności operacji i deterministyczności kroku.
6. Dodać maszyny testowe: identity, double, dodawanie, natychmiastowy halt oraz maszynę z przebiegiem przekraczającym limit paliwa.
7. Utrzymać rozróżnienie między rzeczywistym zatrzymaniem, wynikiem częściowym i wyczerpaniem paliwa.
8. Zweryfikować deterministyczność greedy argmax oraz porządek rozstrzygania remisów.

### Kryteria akceptacji

- [ ] Wszystkie definicje i lematy przechodzą kernel Lean.
- [ ] Testy przypadków granicznych obejmują puste dane, wymiar 1, wartości ujemne tam, gdzie dozwolone, oraz zerowe wektory.
- [ ] Testy semantyki nie utożsamiają fuel exhaustion z diverging.
- [ ] Maszyny regresyjne mają jawne oczekiwane wyniki i status zakończenia.
- [ ] Nie ma niejawnego założenia o dodatnim normalizatorze.

## P2 — Route A: vanilla linear attention

**Priorytet:** krytyczny  
**Status wejściowy:** SOURCE-READY / BUILD-NOT-VERIFIED

### Zadania

1. Przejść wszystkie elementy konstrukcji Route A od token embedding po unembedding.
2. Sprawdzić projekcje WK/WV/WQ i aktualizację RAM-slotu.
3. Sprawdzić odczyt licznika i FFN zero-test.
4. Zweryfikować ścisłego zwycięzcę logitów dla każdego legalnego następnego kroku.
5. Zweryfikować inwariant promptu BOS + unary input.
6. Zweryfikować zgodność jednego kroku transformera z krokiem maszyny.
7. Zweryfikować połączenie z `StateTransition.Respects`, `run_eq` oraz `run_dom`.
8. Dodać testy dla wszystkich rodzajów operacji i dla wielu liczników, nie tylko przykładu double.

### Kryteria akceptacji

- [ ] Wszystkie twierdzenia Route A elaborują się i przechodzą kernel.
- [ ] Pełna symulacja obejmuje start, feed, decyzję, stop i output.
- [ ] `run_eq` i `run_dom` są sprawdzone w testach regresyjnych.
- [ ] Testy obejmują legalny decrement, zero-test, emit i halt.
- [ ] Brak założeń specyficznych dla jednej maszyny w ogólnym twierdzeniu.

## P3 — Route B: delta rule

**Priorytet:** wysoki  
**Status wejściowy:** SOURCE-READY / BUILD-NOT-VERIFIED

### Zadania

1. Zweryfikować dwa niezależne heady: up i down.
2. Potwierdzić równania slotów:
   .
3. Potwierdzić ścisły warunek `α = 1` i siłę zapisu (\\beta = 1/2).
4. Zweryfikować algebraiczną postać wartości decyzyjnej i jej znak dla licznika zerowego oraz dodatniego.
5. Zachować dowód bez założenia stałego dodatniego marginesu — margines może maleć wykładniczo.
6. Zweryfikować lokalny update pamięci po każdej legalnej operacji.
7. Zweryfikować inwariant promptu, `completeRouteBSimulation`, `runEqB` oraz `runDomB`.
8. Uruchomić regresje dla 0, 1, 2 i co najmniej 128 par inkrementacja/dekrementacja; dodać przypadki większe, jeśli koszt elaboracji pozostaje akceptowalny.
9. Dodać test negatywny potwierdzający, że konstrukcja dowodowa nie uprawnia do zamiany `α = 1` na dowolną bramkę `α < 1`.

### Kryteria akceptacji

- [ ] Wszystkie dowody Route B przechodzą kernel Lean.
- [ ] Inwariant dokładnie wiąże oba heady z abstrakcyjnym licznikiem.
- [ ] Decyzja dla zera jest ściśle ujemna, a dla dodatniego licznika ściśle dodatnia.
- [ ] Testy dla dużych liczników pozostają testami exact-ℚ; nie przedstawiać ich jako testów FP.
- [ ] Integracja z interfejsem wspólnym nie wymaga osłabienia kontraktu.

## P4 — Route C: normalized linear attention

**Priorytet:** krytyczny  
**Status wejściowy:** PLANNED — implementacja do wykonania

### Zadania

1. Zdefiniować osobny moduł Route C i nie modyfikować semantyki Route A/B w celu uproszczenia dowodów.
2. Zbudować konstrukcję ze stałym key/query.
3. Zdefiniować licznik przetworzonych tokenów i flagę BOS.
4. Wykazać dokładny wzór normalizatora i jego ścisłą dodatniość dla wszystkich stanów używanych w symulacji.
5. Wykazać reprezentację `c_r/t` i `1/t`, z osobnym przypadkiem inicjalizacji oraz pierwszego tokenu.
6. Zbudować próg zero-testu `1/2` i udowodnić poprawność dla `c_r = 0` oraz `c_r > 0`.
7. Udowodnić aktualizację inwariantu po increment, legalnym decrement, emit i noop.
8. Udowodnić strict-winner dla rzeczywistych logitów skompilowanego transformera.
9. Zbudować pełny inwariant promptu BOS + unary input.
10. Podłączyć trasę do wspólnego kontraktu dopiero po uzyskaniu lokalnych dowodów.
11. Dodać testy graniczne: zero tokenów wejściowych, wejście 1, wiele tokenów, licznik 0, licznik dodatni, wielokrotne operacje i halt.

### Kryteria akceptacji

- [ ] Wszystkie definicje Route C przechodzą build.
- [ ] Dowód dodatniości normalizatora wyklucza dzielenie przez zero.
- [ ] Każdy odczyt normalizowany ma udowodnione warunki dziedziny.
- [ ] Inwariant jest zachowany dla każdej legalnej operacji.
- [ ] Strict-winner wynika z logitów rzeczywistej konstrukcji, a nie z niezależnej funkcji score bez dowodu ich równości.
- [ ] Istnieją `completeRouteCSimulation`, `runEqC`, `runDomC` albo równoważne API zgodne ze wspólnym kontraktem.
- [ ] Testy Route C są importowane przez główny target.

## P5 — Wspólny kontrakt i równoważność tras A/B/C

**Priorytet:** krytyczny

### Zadania

1. Zachować `SimRel` i `Simulates` jako jawne kontrakty warstwy integracyjnej.
2. Podłączyć Route A, Route B i Route C bez ukrywania różnic ich stanów.
3. Dla każdej trasy wykazać: inicjalizację, legalny feed, ścisły wybór tokenu, stop i output.
4. Wykazać dla każdej trasy równoważność częściowych wyników oraz zgodność dziedzin zatrzymania.
5. Dodać wspólne testy kontraktowe uruchamiane osobno dla każdej trasy.
6. Oddzielić własności wspólne od właściwości wynikających z konkretnego mechanizmu attention.

### Kryteria akceptacji

- [ ] Wszystkie trzy kompletne kontrakty są instancjonowane.
- [ ] Dla każdej trasy przechodzą `run_eq` i `run_dom`.
- [ ] Wspólne twierdzenia nie importują szczegółów implementacyjnych konkretnej trasy.
- [ ] Żaden dowód Route B/C nie jest wyprowadzony przez nieuzasadnione utożsamienie pamięci z Route A.
- [ ] Clean build całego repozytorium przechodzi.

## P6 — Most Minsky'ego i funkcje częściowo rekurencyjne

**Priorytet:** krytyczny

### Zadania

1. Zdefiniować strukturalny język programów licznikowych.
2. Zdefiniować jego semantykę big-step lub relacyjną, zachowującą zarówno terminację, jak i rozbieżność.
3. Zaimplementować kompilację konstruktorów `Nat.Partrec'`:
   - zero,
   - successor,
   - projekcje,
   - composition,
   - primitive recursion,
   - μ-search.
4. Zdefiniować kompilację programu strukturalnego do płaskiej maszyny licznikowej.
5. Udowodnić poprawność semantyczną kompilacji w kierunku zachowania wyniku i terminacji.
6. Udowodnić odwrotną własność wymaganą przez dokładne twierdzenie równoważności — bez dopowiadania jej niejawnie.
7. Zdefiniować unary output loop i wykazać zgodność liczby emitów z wynikiem.
8. Dodać testy dla identity, double, dodawania, funkcji częściowej i przykładu niekończącego się.
9. Jawnie kontrolować indeksy, etykiety, świeże liczniki i brak kolizji w kompilatorze.

### Kryteria akceptacji

- [ ] Kompilator obejmuje wszystkie wymagane konstruktory funkcji częściowo rekurencyjnych.
- [ ] Dowody obejmują terminację oraz brak terminu.
- [ ] Kompilacja zachowuje wynik i semantykę unary output.
- [ ] Nie ma ograniczenia do kilku ręcznie wybranych programów.
- [ ] Całość przechodzi kernel Lean bez `sorry` i projektowych aksjomatów.

## P7 — Twierdzenia główne

**Priorytet:** krytyczny

### Zadania

1. Sformułować formalne twierdzenie uniwersalności maszyny licznikowej w zakresie wymaganym przez konstrukcję.
2. Wyprowadzić twierdzenie symulacji dla Route A.
3. Wyprowadzić twierdzenie symulacji dla Route B.
4. Wyprowadzić twierdzenie symulacji dla Route C.
5. Sformułować oddzielne twierdzenia o obliczaniu uniwersalnej funkcji częściowo rekurencyjnej.
6. Sformalizować nierozstrzygalność problemu stopu dla odpowiednich konstrukcji.
7. Wskazać dokładne założenia modelu: exact-ℚ, nieograniczona precyzja, nieograniczona długość generacji, zaprojektowane wagi i greedy decoding.
8. Nie rozszerzać tezy na standardowo trenowane modele, finite precision, sampling ani architektury nieobjęte dowodem.

### Kryteria akceptacji

- [ ] Każde twierdzenie ma osobną, czytelną deklarację.
- [ ] Konstrukcja i statement nie są sprzężone w sposób uniemożliwiający niezależny audyt.
- [ ] Wszystkie zależności dowodowe przechodzą kernel.
- [ ] Dokumentacja opisuje dokładnie zakres i ograniczenia twierdzeń.
- [ ] Wyniki odtwarzają wymagania z pracy źródłowej, z oznaczeniem ewentualnych rozbieżności.

## P8 — Niezależny audyt formalny i odporność dowodów

**Priorytet:** krytyczny — bramka przed publikacją twierdzeń jako zweryfikowanych

### Zadania

1. Zbudować niezależny target challenge, który importuje wyłącznie publiczne deklaracje projektu i minimalne zależności Mathlib.
2. Zautomatyzować audyt aksjomatów deklaracji proof-critical przez mechanizmy Lean.
3. Wykrywać `sorryAx`, nowe aksjomaty, niejawne założenia, `unsafe`, `partial`, `opaque` i nieobjęte zakresem deklaracje.
4. Porównać typy oraz definicje kluczowych twierdzeń z kontraktami specyfikacji.
5. Wykonać kernel replay w świeżym środowisku z przypiętymi zależnościami.
6. Dodać mutation tests: celowo zmienić znak, współczynnik, warunek legalności, update pamięci, normalizator, kolejność tokenów i relację stop/output.
7. Potwierdzić, że challenge tests odrzucają każdą mutację, która narusza twierdzenie.
8. Zapisać trusted base, zależności i granice niezależności audytu.

### Kryteria akceptacji

- [ ] Audyt aksjomatów wykonuje się automatycznie.
- [ ] Każda deklaracja krytyczna ma jawny raport zależności.
- [ ] Kernel replay w czystym środowisku przechodzi.
- [ ] Mutation tests wykrywają wszystkie przygotowane błędne mutacje.
- [ ] Raport audytu jest odtwarzalny i przypięty do konkretnego commita.

## P9 — Runtime finite-precision i symulacje numeryczne

**Priorytet:** wysoki, ale niezależny od proof gate

### Zadania

1. Zdefiniować interfejs runtime niezależny od formalnego modelu.
2. Zaimplementować referencyjny ewaluator exact-rational, używany do porównania z modelem formalnym.
3. Zaimplementować emulację FP16, BF16 i FP32 z jawnie określonymi regułami zaokrąglania.
4. Porównać wynik po każdym kroku z exact-ℚ.
5. Mierzyć błąd stanu, błąd logitów, margines zwycięzcy i pierwszy krok niezgodności decyzji.
6. Testować overflow, underflow, subnormals, NaN, Inf, utratę precyzji i katastrofalne odejmowanie.
7. Testować długie sekwencje, losowe programy i celowo trudne przypadki.
8. Porównać stabilność Route A/B/C; szczególnie monitorować wykładniczo malejący margines Route B.
9. Raportować failure boundary — najkrótszy przebieg i najmniejszy budżet precyzji, dla których decyzje odbiegają od exact-ℚ.
10. Nie klasyfikować runtime finite-precision jako Turing-complete na podstawie formalnego wyniku dla exact-ℚ.

### Kryteria akceptacji

- [ ] Dokładny ewaluator zgadza się z formalnym modelem na wspólnych przypadkach testowych.
- [ ] Testy FP są deterministyczne i odtwarzalne.
- [ ] Raport podaje precyzję, rounding mode, seed, długość przebiegu i konfigurację.
- [ ] Mierzone są błąd i marginesy logitów.
- [ ] Granice awarii są raportowane, a nie ukrywane przez retry lub tolerancje.
- [ ] Runtime ma jawne stany: Idle, Running, Completed, FuelExhausted, NumericalFailure i Error.

## P10 — Adaptery do praktycznych architektur

**Priorytet:** badawczy

### Zakres

Każdy adapter jest osobną hipotezą wymagającą dowodu lub oznaczonego wyniku eksperymentalnego:

1. RMSNorm i normalizacja wyjść attention.
2. SwiGLU, SiLU i inne aktywacje.
3. Sigmoidowe bramki oraz decay (alpha < 1).
4. DeltaNet i warianty delta-rule.
5. Wybrane architektury Qwen/Kimi i inne modele z liniową uwagą.
6. Zmiana tokenizacji, positional encoding i ograniczenia kontekstu.

### Kryteria akceptacji

- [ ] Każdy adapter ma opis różnicy względem modelu źródłowego.
- [ ] Każda własność jest oznaczona jako **proved**, **experimentally supported** albo **unsupported**.
- [ ] Nie przenosi się twierdzeń z modelu bazowego na adapter bez dowodu zachowania kontraktu.
- [ ] Wynik negatywny jest zapisywany jako wynik, a nie pomijany.

## P11 — Wydajność, niezawodność i wydanie

**Priorytet:** końcowy

### Zadania

1. Zmierzyć koszt kroku, skalowanie pamięci, czas kompilacji i elaboracji dowodów.
2. Raportować opóźnienia p50/p95/p99, pamięć RAM i — jeżeli dostępne — GPU.
3. Oddzielić koszt formalnego proof checking od kosztu runtime.
4. Przygotować reprodukowalny build i manifest zależności/SBOM.
5. Przygotować release notes, instrukcję odtworzenia wyników oraz przykłady.
6. Zachować poprzedni stabilny artefakt i procedurę rollback.
7. Nie publikować statusu release-complete przy otwartej bramce krytycznej.

### Kryteria akceptacji

- [ ] Benchmarki można odtworzyć z zapisanej konfiguracji.
- [ ] Build i audyt przechodzą w czystym środowisku.
- [ ] SBOM i licencje zależności są sprawdzone.
- [ ] Dokumentacja ograniczeń exact-ℚ vs finite-precision jest widoczna.
- [ ] Istnieje sprawdzona procedura rollback.
- [ ] Wersja wydania wskazuje commit źródłowy i raporty weryfikacji.

---

## 5. Wymagany zestaw testów

Każdy moduł powinien mieć testy odpowiednie do jego kontraktu. Minimalny zestaw globalny:

| Klasa | Wymagane przypadki |
|---|---|
| Matematyka | puste wektory tam, gdzie dozwolone, wymiar 1, zerowe wartości, wartości ujemne, dokładne ułamki |
| Maszyna | increment, zero/decrement, nielegalny decrement, emit, halt, deterministyczność |
| Dekoder | pusty prompt, BOS, unary input, remis logitów, strict winner, stop/output |
| Route A | update slotu, readout, zero-test, wiele liczników, pełna symulacja |
| Route B | up/down, `α = 1`, (\\beta=1/2), zero, dodatni licznik, bardzo mały margines |
| Route C | dodatni normalizer, BOS, `t > 0`, próg `1/2`, zero i dodatni licznik |
| Integracja | start/feed/decide/stop/output, run equality, halting-domain equivalence |
| Minsky | zero, successor, projekcja, kompozycja, rekursja pierwotna, μ-search, divergence |
| Audyt | sorry/axiom scan, axiom report, kernel replay, mutation rejection |
| Runtime | FP16/BF16/FP32, overflow, underflow, NaN/Inf, drift, długie przebiegi |

Testy powinny obejmować:
- **unit:** małe lematy i operacje;
- **integration:** moduły połączone w jedną trasę;
- **property-based:** generowane skończone maszyny, dane i wymiary, z ustalonym seedem;
- **mutation:** sprawdzenie, czy zestaw testów wykrywa celowo błędne implementacje;
- **reproducibility:** ponowne wykonanie dokładnie tego samego zestawu w czystym środowisku.

Przypadki losowe służą do wykrywania błędów implementacyjnych; nie zastępują dowodów ogólnych.

## 6. Standard raportowania statusu

Każdy punkt roadmapy ma jeden z poniższych statusów:

| Status | Znaczenie |
|---|---|
| PLANNED | Nie rozpoczęto implementacji |
| IN PROGRESS | Trwa implementacja lub analiza |
| SOURCE-READY | Kod źródłowy i deklaracje są obecne; bez potwierdzenia kompilacji |
| BUILD-PASS | Clean build przypiętego środowiska przeszedł |
| PROOF-PASS | Wymagane twierdzenia przeszły kernel i kontrolę zależności |
| EXPERIMENT-PASS | Eksperyment wykonano i odtworzono z raportem |
| BLOCKED | Istnieje konkretny, opisany bloker wraz z dowodem |
| DONE | Wszystkie kryteria akceptacji danej bramki zostały spełnione |

Nie używać statusu DONE dla częściowej implementacji. Jeżeli etap ma kilka niezależnych kryteriów, raportować je oddzielnie. Bloker musi wskazywać próbę, wynik i najkrótszą ścieżkę usunięcia; samo stwierdzenie „brak środowiska” nie zamyka zadania.

## 7. Konwencja commitów i kontroli zmian

- Commitować małe, logicznie spójne porcje na `main`.
- Przed każdym zapisem odświeżyć SHA edytowanego pliku.
- Nie wykonywać równoległych update'ów tego samego pliku.
- Po commicie ponownie odczytać zmieniony plik i sprawdzić HEAD.
- Wiadomości commitów mają wskazywać efekt techniczny, np. `Add Route C positive-normalizer invariant`.
- Dokumentację aktualizować razem ze zmianą kodu, ale dokumentacja nie zastępuje testu.
- Nie resetować historii, nie przepisywać commitów i nie usuwać istniejących prac.

## 8. Najbliższa kolejność wykonawcza

1. **P0:** uruchomić clean build w środowisku z przypiętym Lean 4.33.0 i naprawić wszystkie błędy bez wyłączania modułów.
2. **P1–P3:** domknąć kernel-check rdzenia, semantyki, transformera oraz Route A i B; uzupełnić brakujące testy.
3. **P4:** zaimplementować Route C od definicji pamięci po pełny inwariant i ścisły wybór tokenu.
4. **P5:** uzyskać kompletne instancje wspólnego kontraktu A/B/C.
5. **P6–P8:** sformalizować most Minsky'ego, twierdzenia główne i niezależny audyt.
6. **P9–P11:** opracować runtime, adaptery, benchmarki i wydanie jako oddzielny tor inżynierski.

**Pierwszym zadaniem po zapisaniu tego dokumentu jest P0 — rzeczywisty clean build.** Nie należy rozwijać kolejnych warstw proof-critical na niezweryfikowanej bazie, ponieważ błąd elaboracji w module bazowym może unieważnić pozorny postęp w wielu następnych bramkach.


## 9. Checkpoint P0 — 27 grudnia 2026

**Status:** BLOCKED dla clean build; kontrole statyczne i testy audytora są rozszerzone, ale nie zastępują Lean elaboration ani kernel-check.

### Aktualny stan narzędzi P0

- `scripts/audit_lean.py` parsuje `lakefile.toml` przez Python `tomllib`. Wymaga dokładnego Lean `leanprover/lean4:v4.33.0`, dokładnie jednej zależności `mathlib` i odrzuca jakiekolwiek dodatkowe `require`, zatwierdzonego upstream `https://github.com/leanprover-community/mathlib4.git`, rewizji `db584cd6d46c92f209a44c0f1c829460d327499d`, targetu domyślnego `AINew` i biblioteki `AINew`.
- Audyt maskuje zagnieżdżone komentarze, komentarze liniowe, zwykłe i raw stringi Lean, ale zachowuje kod wykonywalny wewnątrz `s!`/`m!`/`f!`/Lake `v!` i udokumentowanych kontekstów `dbg_trace`, `throwError`/`throwNamedError`, `logNamedError`, `Macro.trace[...]`, `trace[...]`, `trace_goal[...]`, `println!` oraz report macros.
- `docs/LEAN_4_33_PARSER_AUDIT.md` dokumentuje sprawdzone reguły gramatyki z tagu Lean `v4.33.0` i jawnie opisuje ograniczenia skanera leksykalnego. Kontroluje też deklaracje `axiom` z modyfikatorami widoczności `private`/`public`, `protected`, `meta`, `noncomputable`, `unsafe`, `partial`, `nonrec` i atrybutami, pozostałe skróty proof-critical i graf importów.
- `scripts/tests/test_audit_lean.py` zawiera 23 testy jednostkowe, w tym mutacje nieprawidłowego TOML, fałszywych wpisów w komentarzach, błędnej wersji Lean, błędnej rewizji Mathlib i niezatwierdzonego adresu upstream.
- `scripts/route_simulation.py` i `scripts/tests/test_route_simulation.py` stanowią niezależny oracle finite-state: 450 maszyn dla 2 liczników/2 etykiet, 3 600 konfiguracji, 188 160 porównań score oraz 129 kroków sprawdzania dwóch pamięci delta-rule; wejścia brzegowe walidują kształt instrukcji, tuple operacji, wymiary, indeksy i kompletność licznika. poprzedni baseline symulatora miał 6 metod; po rozszerzeniu o przypadki niepoprawnych instrukcji i konfiguracji zestaw symulatora ma 8 metod.
- `scripts/verify.sh` wymaga Python 3.11+, uruchamia 52 testy, audyt źródeł, sprawdza Lean 4.33.0, pobiera cache Mathlib i wykonuje `lake build`. Opcjonalne `VERIFY_LOG_FILE` utrwala środowisko, HEAD, stan drzewa roboczego i pełne wyjście. Metadane Git są pobierane przed utworzeniem logu, co zapobiega samodzielnemu oznaczeniu logu jako dirty.
- Wcześniejszy zestaw 15 testów przeszedł na fixture. Następnie dodano 5 testów skanera i 5 testów integracyjnych verify.sh; poprzedni pełny zestaw unittest: **25/25 PASS** na Python 3.13, uruchomiony na kopiach plików z GitHuba o SHA blob zgodnych z bieżącym `main`. Pięć testów integracyjnych używa wyłącznie atrap Lean/Lake i sprawdza sterowanie przepływem, logowanie i kody błędów; nie symuluje elaboracji Lean. Dodatkowy statyczny przegląd aktualnego drzewa GitHub objął 16/16 plików Lean i 38 wystąpień importów projektowych; wszystkie moduły są osiągalne i nie wykryto naruszeń. Po historycznym przebiegu 25/25 dodano 3 metody audytora (dwa konteksty interpolacji oraz kontrolę dodatkowych zależności) i mutacje deklaracji public axiom. Ukierunkowane próby parser-context: **11/11 PASS**; smoke testy maskera: **32/32 PASS**, w tym prefiksy `s!`/`m!`/`f!`/`v!` ze spacjami i komentarzami, zwykłe stringi, raw stringi i escaped braces. Poprzedni pełny baseline 25/25 PASS pozostaje historyczny. 8 metod symulatora jest obecnie zapisanych; pełny nowy zestaw 52 testów wymaga ponownego uruchomienia. Dodatkowy niezależny oracle JavaScript z dokładną arytmetyką `BigInt` potwierdził 450 maszyn, 3 600 konfiguracji, 13 440 stanów Route B, 188 160 porównań i 129 checkpointów pamięci; nie jest to uruchomienie kodu Python. Wyniki nie stanowią Lean build/kernel-check.
- Ostatni zdalny audyt źródeł obejmował 16 plików Lean i 15 projektowych importów z `AINew.lean`; nie wykrył nierozwiązanych importów ani niedozwolonych konstrukcji w zakresie skanera. Ten wynik jest statyczny.

### Weryfikacja nadal niewykonana

- Lean 4.33.0 i Lake nie są dostępne w bieżącym środowisku roboczym.
- Próba dostępu shell do GitHub zakończyła się błędem DNS; nie można pobrać toolchainu ani zależności z tego hosta.
- Nie wykonano `lake exe cache get`, clean `lake build`, elaboracji deklaracji, kernel replay ani audytu zależności aksjomatów.
- Nie uruchomiono płatnego środowiska zewnętrznego.

**Warunek zamknięcia P0:** wykonać `sh scripts/verify.sh` na środowisku z siecią i przypiętym Lean 4.33.0; naprawić każdy błąd bez wyłączania modułów; zapisać dokładne logi i identyfikator commita. Do tego czasu P0 pozostaje BLOCKED.

### Dodatkowe pokrycie Route B

W `AINew/Tests/RouteB.lean` dodano przykłady ścisłego zwycięzcy dla bezpośredniej instrukcji `increment` i `emit`. To deklaracje źródłowe; bez Lean 4.33.0 nie są oznaczone jako skompilowane ani kernel-checked.


## Aktualizacja — niezależne własności rdzenia exact-ℚ (27 grudnia 2026)

- Dodano `scripts/math_property_oracle.py`, `scripts/tests/test_math_property_oracle.py` i `docs/MATH_PROPERTY_ORACLE.md`.
- Wykonano niezależny evaluator na `fractions.Fraction`: przestrzenie klucza i wartości obejmują wymiary 1–8; seed `20261227`; 8 przypadków na wymiar klucza; łącznie 64 przypadki i 768 dokładnych tożsamości.
- Zakres: rank-one read, zero query, one-hot column read, recurrent/parallel equivalence, additive write, normalizer update, normalized read z dodatnim mianownikiem, rozwinięcie ogólnego delta update, granice β=0/α=0, one-hot interpolation i overwrite.
- Nowe testy: **5/5 PASS** na Python 3.13.5; niezależny skrypt PASS zarówno zwyczajnie, jak i z `python -O`; oba pliki przeszły `py_compile`. SHA blobów lokalnych jest identyczne z SHA blobów na GitHub.
- Na pośrednim checkpointcie oracle matematycznego zestaw miał 41 metod: 23 audytora, 8 symulatora tras, 5 oracle matematycznego i 5 integracyjnych verify.sh. Nie uruchomiono go w całości. Późniejsze testy maszyny licznikowej podniosły bieżący zestaw do 52 metod; pełny zestaw 52 również oczekuje na uruchomienie. Historyczne 25/25 nie obejmuje nowych testów.
- Ten etap realizuje artefakt i testy własnościowe Gate 1, ale nie jest porównaniem przez Lean elaborator ani kernel. P0 nadal BLOCKED; build Lean 4.33.0 oraz audyt proof dependencies pozostają NOT RUN. Nie oznaczać Gate 1 jako DONE.


## Aktualizacja — Gate 2: semantyka maszyny licznikowej (27 grudnia 2026)

- Dodano `scripts/counter_machine_oracle.py`, `scripts/tests/test_counter_machine_oracle.py` i `docs/COUNTER_MACHINE_ORACLE.md`.
- Niezależny model odtwarza instrukcje increment, zero/decrement, emit, halt, konfigurację, inicjalizację wejścia, `nextToken`, `applyToken`, legalność operacji i `runFuel`.
- Zachowano dwie różne reguły: `Nat.sub` w `applyToken` jest nasycane do zera, natomiast kompilowana ścieżka dekrementacji musi spełniać `Legal` i dlatego nie generuje nielegalnego dekrementu.
- Nowy zestaw: **11/11 PASS** na Python 3.13.5 i `python -O`; oba pliki przeszły `py_compile`.
- Wyhaustowano 162 maszyny o dwóch etykietach i jednym liczniku; sprawdzono 972 konfiguracje i równoważność kroku maszyny z wygenerowanym tokenem.
- Identity: wejścia 0–16, wynik n, dokładnie `4n+2` przejść. Double: wejścia 0–16, wynik 2n, `5n+2` przejść. Addition: 81 par wejść 0–8, wynik n+m, `4n+4m+3` przejść.
- Standalone z `--max-input 32`: **1 155/1 155** przypadków (66 identity/double i 1 089 dodawań).
- Zestaw repozytorium ma 52 metody testowe. Pełny zestaw 52 testów nie został jeszcze uruchomiony jedną komendą. Lean 4.33.0, `lake build` i kernel-check pozostają NOT RUN. Gate 2 pozostaje IN PROGRESS do czasu dodania odpowiadających przykładów Lean i builda.


## Aktualizacja — przykłady semantyki maszyn w Lean (27 grudnia 2026)

- Dodano `AINew/Tests/CounterMachine.lean` i podłączono importem w `AINew.lean`; moduł należy do domyślnego targetu.
- Zdefiniowano jawne maszyny Lean identity (2 liczniki, 6 etykiet), double (2/7) oraz addition (3/7), bazujące na aktualnych konstruktorach `CounterMachine` i instrukcjach `Counter.step`.
- Dodano 39 przykładów redukcyjnych: HALTED, output, wyzerowanie liczników, budżety dokładne oraz wykonania o jeden krok za krótkie, które muszą dawać FUEL_EXHAUSTED przy zachowaniu output; testy obejmują również input counter=1 oraz dodawanie 0+3 i 3+0.
- Weryfikacja przez re-fetch GitHub: nowy moduł istnieje na `main`, a `AINew.lean` go importuje.
- Brak Lean 4.33.0/Lake w środowisku oznacza, że przykłady są SOURCE-READY; nie oznaczam ich jako elaborated, BUILD-PASS ani PROOF-PASS. Gate 2 nadal IN PROGRESS, P0 nadal BLOCKED.


## Aktualizacja — kontrola grafu importów po integracji przykładów Lean

- Ponownie odczytano wszystkie 17 plików Lean z gałęzi `main`.
- Graf zależności startujący od `AINew` osiąga wszystkie 17 modułów projektu; nie stwierdzono nieosiągalnych modułów ani brakujących importów lokalnych.
- Pozostałe trzy grupy importów są zewnętrznymi modułami Mathlib (`Mathlib`, `Mathlib.Computability.StateTransition`, `Mathlib.Data.Part`); ich rozwiązywanie wymaga Lake i nie jest potwierdzone tym sprawdzeniem drzewa źródeł.
- `AINew/Tests/CounterMachine.lean` jest importowany przez `AINew.lean` i zawiera 39 przykładów `example`. SHA blobu: `053191f00ddc5066ef99fc9f5c77fa73bef042da`.
- Kontrola grafu to inspekcja źródeł GitHub, nie Lean elaboration ani kernel proof.

## Checkpoint wykonawczy — Gate 2: monotoniczność paliwa (27 grudnia 2026)

### Zaimplementowane artefakty
- `AINew/Machine/Counter.lean`: źródłowe twierdzenie `runFuel_halted_mono`. Udowadnia, że po osiągnięciu `halted final` zwiększenie budżetu o jeden nie zmienia konfiguracji końcowej.
- Ten krok rozszerzono o `runFuel_halted_mono_add`, dowodzące stabilności dla dowolnego dodatkowego budżetu `extra`, indukcyjnie wykorzystując lemat jednoetapowy.
- `scripts/tests/test_counter_machine_oracle.py`: nowa regresja dla identity/double (0–12) oraz addition (0–8 × 0–8); porównuje dokładny budżet z budżetami +1/+2/+9 i wykazuje, że budżet o krok krótszy pozostaje `FUEL_EXHAUSTED`.
- `docs/COUNTER_MACHINE_ORACLE.md`: opis własności i granic dowodu.

### Status weryfikacji
- Zmiany zapisane na istniejącej gałęzi `main`; nie zmieniono toolchainu ani zależności.
- Nowy test nie został uruchomiony; całe 53-metodowe suite oczekuje na wykonanie.
- Twierdzenie Lean pozostaje SOURCE-READY. Brak Lean 4.33.0/Lake oznacza, że elaboracja, clean build i kernel-check są NOT RUN.
- Gate 2 pozostaje IN PROGRESS; P0 pozostaje BLOCKED. Żaden status BUILD-PASS ani PROOF-PASS nie został nadany.

### Następny zakres
Rozszerzyć formalne własności przebiegu o deterministyczność konfiguracji końcowej względem budżetu dowolnego większego niż budżet zatrzymania, a następnie przejść do pełnej walidacji semantyki programu strukturalnego. Nie rozpoczynać Minsky bridge przed potwierdzeniem Gate 2.

## Checkpoint wykonawczy — Gate 2: niezmienniki wyniku runFuel (27 grudnia 2026)

### Zaimplementowane artefakty
- `runFuel_halted_final_is_halt`: wynik `halted` wskazuje wyłącznie konfigurację na instrukcji halt.
- `runFuel_exhausted_current_is_nonhalt`: wynik `fuelExhausted` wskazuje konfigurację z aktywną instrukcją.
- Nowy test oracle obejmuje 162 maszyny, 1 944 konfiguracje i 11 664 przebiegi z limitami paliwa 0–5. Dla statusu kontroluje również liczbę przejść: HALTED ≤ budżet, FUEL_EXHAUSTED = budżet.

### Status weryfikacji
- Wszystkie artefakty i aktualizacje dokumentacji zapisano na `main`.
- Liczba testów repozytorium: 54 metody; nowy test nie został jeszcze uruchomiony.
- Twierdzenia Lean są SOURCE-READY, nie BUILD-PASS ani PROOF-PASS.
- P0 BLOCKED i Gate 2 IN PROGRESS pozostają bez zmian.

### Wyniki wykonania oracle — 27 grudnia 2026
- Odtworzono izolowany harness na podstawie aktualnych zdalnych źródeł oracle i testów.
- Testy maszyny licznikowej: **13/13 PASS** w standardowym Pythonie oraz **13/13 PASS** z `python -O`.
- `py_compile`: PASS.
- Standalone sweep identity/double/addition przy `--max-input 32`: **1 155/1 155 PASS**.
- Wykonanie obejmuje wyłącznie moduł oracle maszyn licznikowych. Pełny zestaw 54 metod repozytorium nie został uruchomiony.
- Nie wykonano Lean elaboration ani kernel-check; twierdzenia Lean są nadal SOURCE-READY.

## Checkpoint wykonawczy — Gate 2: zgodność runFuel z unbounded eval (27 grudnia 2026)

### Artefakty Lean
- `runFuel_halted_mem_eval`: wynik ograniczony `halted` wskazuje stan należący do `StateTransition.eval`.
- `eval_mem_runFuel_halted`: każdy stan z wyniku `StateTransition.eval` ma skończony budżet paliwa, który kończy się tym stanem.
- `runUntilHalt_mem_iff_runFuel_halted`: wyjście należy do unbounded `Part Nat` wtedy i tylko wtedy, gdy istnieje skończone wykonanie `runFuel` z tym samym output.
- Źródłem kontraktu jest przypięty Mathlib: `StateTransition.mem_eval`, `StateTransition.evalInduction` i `Part.mem_map_iff`.

### Testy i ograniczenia
- Dodano metodę testową porównującą bounded run z jawnym śladem przejść (162 maszyny / 1 944 konfiguracje / 11 664 przebiegi, paliwo 0–5).
- Niezależny harness śladowy: **11 664/11 664 PASS**. Nowa metoda unittest nie została jeszcze uruchomiona w module.
- Liczba metod repozytorium: 55. Pełny zestaw oczekuje na wykonanie.
- Lean 4.33.0 elaboration, clean build i kernel-check: NOT RUN. Twierdzenia SOURCE-READY, nie PROOF-PASS.

## Checkpoint wykonawczy — Gate 8: structural partial-recursive programs (27 grudnia 2026)

### Implementacja formalna
- Dodano `AINew/Machine/StructuredProgram.lean` z AST: zero, successor, projekcje lewa/prawa, pair, compose, primitive recursion i mu.
- Denotacja jest częściową funkcją `Nat → Part Nat`; wejścia i argumenty wieloargumentowe kodowane są przez przypięte `Nat.pair`/`Nat.unpair`.
- `partrec_denote` dowodzi, że każda konstrukcja AST należy do `Nat.Partrec`, wykorzystując konstrukcyjne reguły Mathlib (w tym `prec` i `rfind`).
- Testy Lean `AINew/Tests/StructuredProgram.lean` zostały podłączone do głównego targetu.

### Niezależny oracle
- Dodano `scripts/structured_program_oracle.py` i 8 metod testowych.
- Wynik: **8/8 PASS** w normalnym Pythonie i **8/8 PASS** pod `python -O`; `py_compile` PASS.
- Zakres: kodowanie par, projekcje, kompozycja, identity, rekursja pierwotna i μ-search z rozróżnieniem `SEARCH_LIMIT` od divergence.
- Bieżące pełne suite: 63 metody; nie uruchomiono go w całości.

### Status i braki
- Dokumentacja: `docs/STRUCTURED_PROGRAMS.md`.
- Wszystkie artefakty są na `main`; Lean nadal SOURCE-READY, bez elaboracji/kernel-check.
- Nie zaimplementowano jeszcze kompilacji AST do `CounterMachine` ani twierdzenia zachowania semantyki. Gate 8 pozostaje IN PROGRESS; P0 BLOCKED.

## Checkpoint wykonawczy — compiler foundation: disjoint counter relocation (27 grudnia 2026)

### Implementacja Lean
- `AINew/Machine/CounterRelocation.lean` przenosi maszynę do przestrzeni `Option` przez `Option.some`; `none` pozostaje zarezerwowane dla otaczającego kompilatora.
- `liftMachine_none_halts` i `liftConfiguration_none_counter` utrwalają warunki pustej przestrzeni zewnętrznej.
- `step_lift` dowodzi zgodności pojedynczego kroku; `runFuel_lift` rozszerza ją na każdy budżet paliwa, zachowując status i mapowaną konfigurację końcową.
- Przykłady zostały podłączone przez `AINew.lean` do domyślnego targetu.

### Testy
- Dodano niezależny oracle relokacji i 3 testy: 1 944 konfiguracje dla kroku oraz 11 664 przebiegi ograniczone.
- Lokalny harness: **3/3 PASS** standardowo oraz **3/3 PASS** pod `python -O`; `py_compile` PASS. Harness korzystał z kompatybilnej lokalnej implementacji kontraktu CounterMachine; nie był to pełny checkout.
- Pełny zestaw repozytorium: 66 metod, nieuruchomiony w całości.

### Granice
- Ten moduł relokuje pojedynczy fragment, ale nie łączy jeszcze dwóch fragmentów ani nie przekazuje wartości roboczej z jednego programu do drugiego.
- Lean 4.33.0 elaboration, build i kernel-check: NOT RUN. Gate 8 IN PROGRESS; P0 BLOCKED.

## Checkpoint wykonawczy — compiler foundation: sequential counter-machine composition (27 grudnia 2026)

### Implementacja Lean
- Dodano `AINew/Machine/CounterComposition.lean`.
- `CompositionLabel` tworzy osobne warianty `first`, `second` i `transfer returnLabel`; liczniki obu fragmentów są łączone przez `Sum`.
- `composeMachine` mapuje instrukcje obu maszyn do rozłącznych przestrzeni i zastępuje halt pierwszego fragmentu pętlą transferu `firstResult → secondInput`.
- Udowodniono lokalne kontrakty zachowania kroku dla zwykłych instrukcji obu fragmentów (`step_first_fragment`, `step_second_fragment`), trzech faz handoff (`step_first_halt_zero`, `step_first_halt_positive`, `step_transfer`) oraz lematy zachowania obu przestrzeni rejestrów.
- `AINew/Tests/CounterComposition.lean` włączono do domyślnego targetu.

### Symulacje
- Dodano oracle i 5 testów kompozycji.
- Transfer: 13 wartości źródła × 5 istniejących wartości wejścia celu.
- Pełne złożenie identity→double: wejścia 0–256 (**257/257 PASS**); budżet dokładny `9n+4`, budżet `9n+3` daje FUEL_EXHAUSTED.
- Izolowany harness: **4/4 PASS** normalnie, **4/4 PASS** pod `python -O`; `py_compile` PASS.
- Full suite ma 71 metod, ale nie uruchomiono go w całości.

### Ograniczenia
- Brakuje jeszcze ogólnego theorem łączącego `runFuel` skomponowanej maszyny z sekwencyjnym `runFuel` komponentów oraz twierdzenia zachowania denotacji częściowej.
- Wynik strukturalny jest przekazywany przez rejestry; pole `output` pozostaje wspólne i addytywne.
- Lean elaboration, build i kernel-check: NOT RUN. Gate 8 IN PROGRESS; P0 BLOCKED.

## Checkpoint wykonawczy — compiler foundation: exact transfer-loop theorem (27 grudnia 2026)

### Formalizacja Lean
- Dodano `AINew/Machine/CounterCompositionLoop.lean` i podłączono przykłady w `AINew/Tests/CounterCompositionLoop.lean` do domyślnego targetu.
- `Steps` indeksuje dokładną liczbę kroków. `runFuel_of_steps` dowodzi, że uruchomienie z budżetem równym długości śladu jest równoważne obserwacji zerowego budżetu na stanie końcowym.
- `transfer_loop_steps`: dokładnie `2*n+1` kroków prowadzi z rejestru źródłowego `n` do startu drugiego fragmentu.
- `transfer_loop_prefix_steps`: dokładnie `2*n` kroków prowadzi do pierwszego testu źródła po zakończeniu wszystkich par dekrementacja/inkrementacja, przed końcowym skokiem zero.
- `runFuel_transfer_loop_status`: status przy dokładnym budżecie zależy od instrukcji startowej drugiej maszyny.
- `runFuel_transfer_loop_one_short`: jeden krok mniej daje `FUEL_EXHAUSTED` na pierwszym punkcie testu.
- Lemy store: źródło zero, cel `old+n`, wszystkie niezaznaczone rejestry zachowane; globalny output pozostaje bez zmian podczas samego transferu.

### Testy i ograniczenia
- Dodano szóstą metodę testową: 771 dokładnych i 771 skróconych przebiegów dla 0–256 przy trzech wartościach początkowego celu.
- Lokalny model referencyjny: **6/6 PASS** na Python 3.13; dokładne zdalne testy unittest i pełny zestaw 72 metod nie zostały uruchomione.
- Lean elaboration, build, kernel-check: NOT RUN. Cały moduł pozostaje SOURCE-READY, a nie PROOF-PASS.
- Gate 8 IN PROGRESS; P0 BLOCKED.

## Checkpoint wykonawczy — compiler foundation: sequential trace composition (27 grudnia 2026)

### Twierdzenia Lean
- `Steps.append` skleja ślady o wspólnym stanie pośrednim.
- `steps_first_fragment` i `steps_second_fragment` przenoszą skończone ślady do namespace linkera, zachowując pojedyncze kroki i efekty `Emit`.
- `compose_steps_of_sequential_steps` dowodzi, że pierwszy ślad + transfer `2*n+1` + drugi ślad tworzą jeden ślad linkera o długości `firstFuel + ((2*n+1)+secondFuel)`.
- `runFuel_compose_of_sequential_steps` wiąże złożony ślad z `runFuel`.
- `runFuel_compose_halted` i `runFuel_compose_exhausted` rozróżniają dokładny wynik HALTED od FUEL_EXHAUSTED na stanie końcowym drugiego śladu.
- `runUntilHalt_compose_mem` przenosi zakończone złożenie do `Part`-denotacji nieograniczonej maszyny.

### Przykłady i regresje
- Lean: pierwszy fragment emituje raz i kończy z rejestrem wyniku = 2; transfer zajmuje 5 kroków; drugi fragment wykonuje increment i halt; cały przebieg ma dokładnie 7 kroków, a global output = 1.
- Lean: osobny przykład pokazuje `FUEL_EXHAUSTED`, gdy drugi trace kończy się na aktywnej instrukcji.
- Python: rozszerzono istniejącą regresję identity→double, rozdzielając przebieg 257 wejść na pierwszy fragment i suffix; konfiguracja po połączeniu musi być identyczna z niepodzielonym uruchomieniem.
- Liczba testów pozostaje 72 (6 kompozycji).

### Ograniczenia
- Lean 4.33.0 elaboration, `lake build` i kernel-check: NOT RUN. Źródła są SOURCE-READY, nie PROOF-PASS.
- Dowiedziono kierunkowego twierdzenia dla skończonych śladów; odwrotna dekompozycja i pełne zachowanie/odbicie divergence pozostają otwarte.
- Gate 8 IN PROGRESS; P0 BLOCKED.

## Checkpoint wykonawczy — compiler foundation: restricted reverse simulation (27 grudnia 2026)

### Odwracanie segmentów Lean
- `FirstNamespaceTrace` + `firstNamespaceTrace_iff_steps`: równoważność dokładnych śladów pierwszego komponentu, pod warunkiem że wszystkie kroki pozostają w jego namespace. Warunek wyklucza pętle transferu wracające do etykiety pierwszego haltu.
- `step_first_fragment_inv`, `step_second_fragment_inv`, `steps_second_fragment_iff`: odzyskiwanie oryginalnych kroków i śladów obu komponentów.
- `step_transfer_inv` i `step_first_halt_inv`: odwracanie kontrolera i klasyfikacja wyjścia zero/transfer na pierwszym halt.
- `Steps.final_unique`, `Steps.length_unique_of_halted_final`: deterministyczne ślady kończące się na halt mają ten sam stan i długość.
- `transfer_loop_terminal_trace_unique`: w terminalnym przypadku `second.start = halt` dowodzi jedynego końcowego stanu oraz długości `2*n+1`.

### Oracle i regresje
- Dodano reverse helpers do `scripts/counter_composition_oracle.py`.
- Dodano 2 metody testowe: odwrotna klasyfikacja kroków dla 162 maszyn i odwrócenie transferu dla każdej etykiety powrotu, 6 wartości źródła i 4 wartości celu.
- Kompozycja: 8 metod; całe repozytorium: 74 metody. Nowe metody nie zostały jeszcze uruchomione; pełny zestaw 74 metod NOT RUN.

### Ograniczenia
- Odwrotność jest ograniczona do czystych segmentów pierwszej/drugiej przestrzeni i terminalnego przypadku transferu.
- Brak jeszcze rozkładu dowolnego przebiegu, gdy drugi start jest aktywny; pełne zachowanie/odbicie divergence i równoważność partiality pozostają otwarte.
- Lean elaboration, build, kernel-check: NOT RUN. SOURCE-READY, nie PROOF-PASS. Gate 8 IN PROGRESS; P0 BLOCKED.

## Checkpoint wykonawczy — compiler foundation: complete FIRST → SECOND finite-trace decomposition (27 grudnia 2026)

### Formalizacja Lean
- `SequentialLinkedRun` jest indukcyjnym certyfikatem trzech rodzajów segmentów: zwykły niehaltingowy krok FIRST; pełna dwukrokowa runda transferu; zero-exit plus dowolny skończony ślad SECOND.
- `SequentialLinkedRun.sound` mapuje certyfikat na dokładny `Steps` linkera.
- `steps_compose_decompose` odwraca kierunek dla każdego skończonego śladu od osadzonego stanu FIRST do osadzonego stanu SECOND. Obejmuje aktywny endpoint drugiego programu.
- `steps_second_preserves_first` zachowuje dokładną pierwszą przestrzeń liczników podczas suffixu drugiego programu.

### Python oracle i regresje
- `TransferCycle`, `LinkedTraceDecomposition` i `decompose_linked_execution` zapisują osobne ślady obu komponentów, kompletne cykle transferu, niedokończony transfer i liczbę przejść.
- Dwa nowe testy: pełny przebieg z aktywnym wejściem SECOND i pełnym suffixem (0–16) oraz częściowe przebiegi kończące się przed halt FIRST lub w połowie transferu (1–16).
- Testy sprawdzają kolejność source values `n,n-1,...,1`, sekwencję faz FIRST→TRANSFER→FIRST i sumę budżetów bez utraty przejść.
- Zestaw repository: 76 metod, w tym 10 oracle kompozycji. Nowe testy nieuruchomione; full suite NOT RUN.

### Granice i weryfikacja
- Lean 4.33.0 elaboration, build, kernel-check: NOT RUN. SOURCE-READY, nie PROOF-PASS.
- Twierdzenie obejmuje kompletny crossing FIRST→SECOND, także aktywny endpoint. Formalne świadectwa dla śladów kończących się przed SECOND (FIRST/TRANSFER), równoważność partiality oraz divergence preservation/reflection pozostają otwarte.
- Gate 8 IN PROGRESS; P0 BLOCKED.

## Checkpoint wykonawczy — compiler foundation: exact decomposition fuel algebra (27 grudnia 2026)

- `SequentialLinkedRun` jest certyfikatem danych w `Type`, aby obliczalnie wydobywać statystyki konstruktorów; wcześniejsze umieszczenie go w `Prop` uniemożliwiałoby eliminację do `Nat`.
- Dodano projekcje `firstStepCount`, `transferRoundCount`, `secondStepCount` i `firstHaltValue`.
- `final_result_zero`: wskazany rejestr wyniku FIRST po transferze ma zero.
- `transferRoundCount_eq_firstHaltValue`: liczba zakończonych rund jest dokładnie oryginalną wartością wyniku na pierwszej granicy halt.
- `fuel_decomposition` i `fuel_decomposition_using_firstHaltValue` dowodzą `T = T_first + (2*n+1) + T_second`.
- Przykład aktywnego wejścia SECOND kontroluje `T=1+(2*2+1)+0=6`.
- Status: SOURCE-READY. Lean elaboration/build/kernel-check i pełne 76 testów NOT RUN. Gate 8 IN PROGRESS; P0 BLOCKED.

## Checkpoint wykonawczy — compiler foundation: phase-complete finite-prefix decomposition (27 grudnia 2026)

### Gramatyka certyfikatu
- `SequentialLinkedPrefix` jest certyfikatem danych i opisuje każdy prefiks od FIRST do dowolnej fazy końcowej.
- `stopFirst`: endpoint FIRST bez kroku; `firstStep`: zwykły krok FIRST; `stopTransfer`: jeden krok dekrementacji do TRANSFER; `transferRound`: dwa kroki kompletnej rundy; `enterSecond`: zero-exit i dowolny suffix SECOND.
- `SequentialLinkedPrefix.sound`: certyfikat → dokładny ślad `Steps`.
- `steps_from_second_decompose`: odwrotność suffixu SECOND z dowolnym endpointem.
- `steps_compose_prefix_decompose`: pełna dekompozycja dowolnego skończonego prefiksu od FIRST, także zakończonego w FIRST lub w połowie TRANSFER.

### Regresje
- Lean: przykład endpointu FIRST przy paliwie 0, TRANSFER po dekrementacji oraz aktywnego SECOND.
- Python oracle: pozostaje 10 metod kompozycji; łączne suite ma 76 metod. Nowych metod Python nie dodano.

### Ograniczenia
- Lean 4.33.0 elaboration, build, kernel-check: NOT RUN. SOURCE-READY, nie PROOF-PASS.
- Otwarta pozostaje równoważność semantyk częściowych i zachowanie/odbicie divergence w obie strony.
- Gate 8 IN PROGRESS; P0 BLOCKED.

## Checkpoint wykonawczy — compiler foundation: BigStep i divergence dla CounterMachine (27 grudnia 2026)

### Nowy moduł
- `AINew/Machine/CounterBigStep.lean` wprowadza indukcyjną semantykę zakończenia `BigStep` oraz predykat `Diverges` oparty na wyczerpaniu każdego skończonego budżetu.
- `BigStep.to_runFuel` oraz `runFuel_halted_to_BigStep`: obie strony równoważności big-step i bounded execution.
- `BigStep.iff_exists_runFuel`: równoważność w postaci jednego kontraktu.
- `runUntilHalt_mem_iff_BigStep`: dokładna zgodność z członkostwem wyniku w `Part`.
- `BigStep.deterministic`: unikalny output.
- `Diverges.active_frontier`: każdy skończony frontier pozostaje na instrukcji niehaltującej.
- `no_BigStep_iff_Diverges`: brak finite big-step iff wyczerpanie wszystkich budżetów.
- `runUntilHalt_no_output_iff_Diverges`: brak dowolnego wyniku `Part` iff divergence.

### Regresje i integracja
- `AINew/Tests/CounterBigStep.lean`: natychmiastowy halt, Emit→halt, deterministyczność, self-increment loop i aktywny frontier.
- Moduł i testy są importowane przez domyślny `AINew.lean`.
- Python: 76 metod; nie dodano nowych testów unittest. Regresje są w Lean i nie były jeszcze uruchomione przez kompilator.

### Granice
- Wynik dotyczy pojedynczej `CounterMachine`. Kompilacja `StructuredProgram` do CounterMachine oraz lifting big-step/Part/divergence na AST pozostają otwarte.
- Lean 4.33.0 elaboration, build, kernel-check i pełny Python suite: NOT RUN. SOURCE-READY, nie PROOF-PASS.
- Gate 8 IN PROGRESS; P0 BLOCKED.

## Checkpoint wykonawczy — compiler foundation: Zero / Successor / Composition (27 grudnia 2026)

### ABI i semantyka wyniku
- `CompiledProgram` przechowuje maszynę, typy rejestrów/etykiet, `inputCounter` i `resultCounter`.
- `denoteCompiled` odczytuje wybrany rejestr przez `runUntilHaltRegister`; `Emit` pozostaje odrębnym, globalnym efektem i nie jest utożsamiany z wynikiem funkcji.
- `RegisterBigStep` oraz `runUntilHaltRegister_mem_iff_RegisterBigStep` łączą big-step i Part dla dedykowanego rejestru; `RegisterBigStep.to_steps` odzyskuje dokładny ślad.

### Pierwsze obniżki
- Zero: maszyna natychmiast haltuje, rejestr wyniku pozostaje zerowy; `zeroCompiled_correct`.
- Successor: wejście jest konsumowane przez pętlę decrement/increment, końcowy increment ustawia wynik na `n+1`; `successor_register_bigStep_aux`, `successorCompiled_correct`.
- Composition: `composeCompiled` łączy inner jako FIRST i outer jako SECOND, przekazując inner.resultCounter do outer.inputCounter. `step_shiftOutput`/`RegisterBigStep.output_shift` zachowują historię Emit; `composeCompiled_registerBigStep` i `composeCompiled_preserves_values` dowodzą kierunkowego zachowania złożenia.

### Kompilator AST
- `compileSupported` przyjmuje Zero, Successor oraz rekurencyjne Composition.
- `leftProjection`, `rightProjection`, Pair, primitive recursion i μ-search zwracają `none`; żadna niezaimplementowana konstrukcja nie dostaje placeholdera.
- `compileSupported_preserves_defined_results` dowodzi, że każdy zdefiniowany wynik źródłowego AST z zaakceptowanego fragmentu pozostaje określony i ma tę samą wartość w maszynie skompilowanej.
- Regresje: Zero/Successor, ABI, płytkie i zagnieżdżone Composition, źródłowy AST i fail-closed pozostałych konstruktorów.

### Granice i weryfikacja
- Kierunek reverse/completeness pozostaje otwarty; cały AST nie jest jeszcze kompilowany.
- Python suite: 76 metod, bez nowych metod unittest. Regresje Lean nieuruchomione.
- Lean 4.33.0 elaboration, build, kernel-check: NOT RUN. SOURCE-READY, nie PROOF-PASS.
- Gate 8 IN PROGRESS; P0 BLOCKED.

## Checkpoint wykonawczy — compiler foundation: exact bidirectional Part semantics (27 grudnia 2026)

- `compileSupported_total`: każdy zaakceptowany AST jest totalny — Zero i Successor są bazami, Composition zachowuje totalność.
- `compileSupported_reflects_defined_results`: wynik z Part skompilowanej maszyny należy również do Part źródłowego AST.
- `compileSupported_correct_iff`: dwukierunkowa równoważność członkostwa Part dla każdego AST przyjętego przez kompilator.
- Jednoznaczność Part (`Part.mem_unique`) wiąże wynik maszyny z jedynym wynikiem źródłowym; brak divergence wynika z totalności obecnie zaakceptowanego podzbioru.
- Regresje Lean: Zero, Successor, Zero→Successor, zagnieżdżona Composition, totalność i dokładna równoważność Part.
- Pełny AST nie jest jeszcze obsłużony: projekcje, Pair, primitive recursion i μ-search są jawnie odrzucane (`none`).
- Python: 76 metod; nowych unittest brak. Lean 4.33.0 elaboracja/build/kernel-check i pełny Python suite: NOT RUN. SOURCE-READY, nie PROOF-PASS.
- Gate 8 IN PROGRESS; P0 BLOCKED.

## Checkpoint wykonawczy — compiler macros: source-preserving register copy (27 grudnia 2026)

- Dodano `AINew/Machine/CounterCopy.lean`, trzy rejestry: source, destination, scratch; sześć instrukcji/etykiet; bez prymitywnej instrukcji copy.
- Semantyka: `(S,D,T,O) -> (S,D+S,0,O)` dla wejściowego scratch=0.
- Faza transferu: `3*n+1`; faza restore: `2*n+1`; pełny przebieg: `5*n+2`.
- `copy_steps`, `runFuel_copy_exact` i `runFuel_copy_one_short` dowodzą dokładnego końca i granicy paliwa; `copy_register_bigStep` i `copy_register_part_correct` wiążą target register z Part.
- Dodano `scripts/counter_copy_oracle.py` i 6 metod testowych: zakres source 0–33, destination grid 20×20, output invariant, one-short, walidacja i deterministyczność. 6/6 PASS normalnie i pod `python -O`; `py_compile` PASS.
- Import modułu oraz Lean regressions dodane do default targetu. Inwentarz: 82 metody Python/9 plików; pełny suite nieuruchomiony jako komplet.
- Następny zakres: Cantor pairing/unpairing. Copy macro samo nie realizuje jeszcze projekcji ani pair.
- Lean 4.33.0, `lake build`, kernel-check: NOT RUN. SOURCE-READY, nie PROOF-PASS. Gate 8 IN PROGRESS; P0 BLOCKED.

## Checkpoint wykonawczy — compiler arithmetic: czterorejestrowe mnożenie (28 grudnia 2026)

- Dodano `AINew/Machine/CounterArithmetic.lean` i testy Lean; moduły podłączone do default targetu.
- Rejestry: multiplicand (preserved), multiplier (consumed), accumulator (adds product), scratch (cleared). `Emit` history unchanged.
- Jedna addytywna runda kosztuje `5*a+2`, razem z dekrementacją mnożnika `5*a+3`; po `b` rundach i końcowym zerowym teście całkowity koszt wynosi `b*(5*a+3)+1`.
- `multiply_steps`, `multiply_prefix_steps`, `runFuel_multiply_exact` i `runFuel_multiply_one_short` dowodzą dokładnej długości oraz granicy paliwa.
- `multiplyAccumulator_eq` dowodzi `r+a*b`; `multiply_steps_result` i `multiply_part_correct` łączą wynik z rejestrowym BigStep i Part.
- Niezależny oracle i 6 testów: 6/6 PASS normalnie oraz pod `python -O`; `py_compile` PASS.
- Python inventory: 88 metod w 10 plikach; pełny suite nieuruchomiony jako jeden checkout.
- Cantor `pair/unpair` wciąż otwarte: compare/max/min, square-root/decode, następnie projekcje i Pair w `compileSupported`.
- Lean 4.33.0 elaboracja/build/kernel-check NOT RUN; SOURCE-READY, nie PROOF-PASS. Gate 8 IN PROGRESS; P0 BLOCKED.

## Checkpoint wykonawczy — compiler arithmetic: source-preserving comparison (28 grudnia 2026)

- `CounterCompare.lean`: sześć rejestrów, 15 etykiet; wynik rejestru R4: 0=LT, 1=EQ, 2=GT; R5 to niezmienny zero sentinel.
- Algorytm równolegle dekrementuje oba argumenty, odkłada wartości w scratch, koduje wynik i odtwarza operand-y oraz scratch.
- `compareFuel`: LT=`8*a+8+2*sA+2*sB`; EQ=`8*a+5+...`; GT=`8*b+9+2*sA+2*sB`.
- `compare_steps_aux`, `compare_steps`, `runFuel_compare_exact`, `compare_part_correct` formalizują dokładny przebieg, wynik i membership w Part.
- Python oracle: 10 000 przypadków exact + 768 one-short PASS w niezależnej symulacji. Regresje unittest: 6 metod; inwentarz 94 metod/11 plików.
- Import maszyny i testów do default targetu. Specyfikacja `docs/COUNTER_COMPARE_MACRO.md`.
- Następny zakres: max/min i odejmowanie rejestrowe, potem oba wielomiany `Nat.pair`, następnie integer square root i `Nat.unpair`.
- Lean 4.33.0 elaboracja/build/kernel-check NOT RUN. SOURCE-READY, nie PROOF-PASS. Gate 8 IN PROGRESS; P0 BLOCKED.

## Checkpoint wykonawczy — compiler arithmetic: subtraction i jednoprzebiegowe min/max (29 grudnia 2026)

### Saturating subtraction
- `CounterSubtract.lean`: dwa rejestry, trzy etykiety; wynik R0=`Nat.sub a b`, R1=`Nat.sub b (a+1)`, globalny output bez zmian.
- Koszt: `2*b+1` gdy `b≤a`; `2*a+2` gdy `b>a`.
- `subtract_steps`, `runFuel_subtract_exact`, `subtract_part_correct`.
- Niezależny oracle: 7/7 PASS normalnie i pod `python -O`; pary 0–40, exact/one-short, residual, walidacja.

### Simultaneous min/max
- `CounterMinMax.lean`: R0/R1 zużywane, R2 += min(a,b), R3 += max(a,b), output invariant.
- Algorytm parowanych dekrementacji liczy minimum i maksimum jednocześnie; pozostały operand trafia wyłącznie do maksimum.
- Dokładny koszt `2*(a+b)+2`; `minMax_steps`, `runFuel_minMax_exact`, `minMax_part_correct_min/max`.
- Niezależny oracle: 7/7 PASS normalnie i pod `python -O`; operand grids, akumulatory, one-short, zero boundaries.

### Integracja i ograniczenia
- Oba moduły i testy w default target `AINew.lean`.
- Inwentarz: 108 metod Python w 13 plikach testowych. Pełny suite nieuruchomiony jako jeden checkout.
- Obie maszyny są destrukcyjne i nie są jeszcze podłączone do `compileSupported`; kopiowanie wejść należy wykonać wcześniej.
- Następny etap: dedykowana maszyna Square, potem definicyjne gałęzie Mathlib `Nat.pair` i dowód zgodności; `Nat.unpair` po implementacji integer square root/decode.
- Lean 4.33.0 elaboration/build/kernel-check NOT RUN. SOURCE-READY, nie PROOF-PASS; Gate 8 IN PROGRESS; P0 BLOCKED.

### Uzupełnienie — kontrakt Mathlib `Nat.min` / `Nat.max`
- `counterMin_eq_nat_min` i `counterMax_eq_nat_max` wiążą oba rejestry wynikowe bezpośrednio z funkcjami Mathlib.
- Dodano dwie regresje Lean; Python inventory pozostaje na poziomie 108 metod/13 plików.
- Kernel-check nadal NOT RUN.
