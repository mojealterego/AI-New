# Analiza źródła: arXiv:2612.39772v1

## Identyfikacja

- Tytuł: Linear-Attention Transformers Are Turing Complete: A Machine-Checked Proof in Lean 4
- Autor: Shaotong Sun
- Wersja: v1
- Data zgłoszenia: 22 grudnia 2026 r.
- Zakres: 39 stron, 12 tabel
- Podstawa: dostarczony przez użytkownika plik PDF 2612.39772v1.pdf

## Teza główna

Praca dowodzi w Lean 4, że jednowarstwowe transformatory z trzema rodzajami liniowej uwagi są Turing-kompletne w modelu obliczeń na dokładnych liczbach wymiernych z nieograniczoną precyzją i nieograniczonym generowaniem tokenów.

Dla każdej funkcji częściowo rekurencyjnej istnieje jeden ustalony transformer, który na wejściu bos a^n zatrzymuje się dokładnie wtedy, gdy funkcja jest określona, i generuje jej wynik w kodowaniu unary.

## Trzy trasy konstrukcyjne

| Trasa | Mechanizm | Reprezentacja liczników | Precyzja po t krokach |
|---|---|---|---|
| A | vanilla linear attention | wartości całkowite w stanie macierzy S | O(log t) bitów |
| B | delta rule | dwa gniazda: 1 - 2^-a oraz 1 - 2^-b | O(t) bitów |
| C | normalized linear attention | liczniki podzielone przez liczbę odczytanych tokenów | O(log t) bitów |

### Trasa A

Jeden head zapisuje przyrost przez S ← S + v kᵀ. Kolumna odpowiadająca licznikowi zawiera jego aktualną wartość. Odczyt jest równy S q. Sieć feed-forward i unembedding wybierają prawidłowy następny token na podstawie etykiety oraz testowanego licznika.

### Trasa B

Dwa heady delta-rule śledzą osobno inkrementacje i dekrementacje. Zapis o sile 1/2 daje wartości 1 - 2^-a i 1 - 2^-b. Znak specjalnie skonstruowanej wartości decyzyjnej rozróżnia licznik zero od dodatniego. Trasa wymaga liniowego wzrostu liczby bitów i zakłada bramkę zaniku α równą dokładnie 1.

### Trasa C

Stały klucz i query dają normalizator równy liczbie tokenów. Stan przechowuje liczniki i flagę BOS, a readout zawiera c_r/t oraz 1/t. Test z progiem 1/2 rozróżnia zero od wartości dodatniej.

## Symulacja maszyny

Token wygenerowany w kroku reprezentuje etykietę maszyny po wykonaniu instrukcji i rodzaj wykonanej operacji. Ostatni token przenosi etykietę; macierz stanu uwagi przechowuje liczniki.

Maszyna posiada instrukcje:

- inc r ℓ': zwiększa licznik r i przechodzi do ℓ';
- jzdec r ℓz ℓp: przechodzi do ℓz, jeśli licznik jest zerem; w przeciwnym razie dekrementuje go i przechodzi do ℓp;
- out ℓ': emituje jedną jednostkę wyniku;
- halt: zatrzymuje wykonanie.

Poprawność symulacji jest rozbita na lokalne własności: inicjalizację, aktualizację reprezentacji po legalnym tokenie, ścisły wybór właściwego tokenu oraz zgodność tokenów stop/output z semantyką maszyny.

## Formalizacja Minsky'ego

Druga część dowodu kompiluje funkcje Nat.Partrec' Mathlib do strukturalnych programów licznikowych, a następnie do płaskich maszyn licznikowych. Dowód ma zachowywać terminację i rozbieżność w obu kierunkach. Końcowa pętla emituje wynik unary.

## Wyniki formalne

- Theorem 1: zupełność Turinga dla vanilla, delta-rule i normalized linear attention.
- Theorem 2: nierozstrzygalność problemu stopu dla każdej z trzech konstrukcji.
- Theorem 3: twierdzenie Minsky'ego sformalizowane w Lean.
- Proposition 1: model o skończonej liczbie osiągalnych stanów rozpoznaje wyłącznie języki regularne.

Praca podaje 2 212 deklaracji i audyt zależności wyłącznie od trzech standardowych aksjomatów Lean: propext, Classical.choice, Quot.sound.

## Granice wyniku — wymagane w AI-New

Praca nie dowodzi, że wytrenowane LLM implementują tę konstrukcję. Nie dowodzi też równoważności Turinga w kierunku odwrotnym. Zdefiniowany model pomija między innymi trening, softmax/full-attention, normalizację warstw, positional encoding, sampling i arytmetykę zmiennoprzecinkową.

Istotne luki względem modeli wdrożeniowych:
1. RMSNorm przed subwarstwami i normalizacja wyjść headów nie są objęte dowodem.
2. ReLU nie jest zastąpione przez gładkie aktywacje, takie jak SwiGLU.
3. Trasa B wymaga α = 1; bramka sigmoidowa ściśle mniejsza od 1 powodowałaby zanik przechowywanych liczników.
4. Trasy A/C używają wartości o znaku ±1 i nie obejmują aktywacji SiLU na wartościach.

W stałej precyzji i stałym rozmiarze stanu liczba osiągalnych stanów jest skończona. Dlatego nie wolno przenosić tezy Turing-complete na zwykły runtime z FP16/BF16/FP32.

## Konsekwencje inżynierskie

- Dokładny model racjonalny jest warstwą dowodową, a nie bezpośrednio produkcyjnym formatem obliczeń.
- Runtime skończonej precyzji musi raportować utratę gwarancji formalnych i mierzyć błąd numeryczny.
- Każda trasa wymaga osobnego inwariantu i osobnych testów.
- Dowód twierdzenia nie zastępuje walidacji, czy formalne definicje odpowiadają zamierzonej architekturze.
- Wynik Turing-complete nie jest wynikiem dotyczącym AGI, jakości językowej, uczenia ani efektywności.

## Odniesienia

- Artykuł: https://arxiv.org/abs/2612.39772
- PDF: https://arxiv.org/pdf/2612.39772
- Formalizacja wskazana przy pracy: https://github.com/sauceeeeage/linearTransformer_turingCompleteness
- Szczegółowy commit referencyjny: 59270549521095d01fa71e21f858f9300bc19fa6
