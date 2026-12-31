# Rejestr projektów

Repozytorium `AI-New` obsługuje wiele niezależnych projektów. Rejestr jest jedynym centralnym spisem katalogów projektowych. Ścieżki wymienione poniżej są podane względem katalogu głównego repozytorium, chyba że zaznaczono inaczej.

## Aktywne projekty

### Linear-Attention Transformers

- **Katalog:** `Linear-Attention Transformers/`
- **README:** [Linear-Attention Transformers/README.md](Linear-Attention%20Transformers/README.md)
- **Kod formalny:** `Linear-Attention Transformers/AINew/`
- **Podstawy kompilatora:** `Linear-Attention Transformers/AINew/Machine/CounterRelocation.lean` (izolowanie przestrzeni etykiet/liczników i zachowanie runFuel).
- **Big-step i divergence:** `Linear-Attention Transformers/AINew/Machine/CounterBigStep.lean` (`BigStep`, `Diverges`, równoważność `runFuel`/`Part`, deterministyczność wyniku i brak wyniku ↔ divergence; SOURCE-READY, kernel-check oczekuje).
- **Kompilator AST do CounterMachine:** `Linear-Attention Transformers/AINew/Machine/CounterCompilation.lean` (`CompiledProgram` ABI, Zero/Successor/Composition, rejestr-wynikowa semantyka `Part`, dwukierunkowa równoważność `Part` dla przyjmowanego podzbioru totalnego; pozostałe konstruktory fail-closed; SOURCE-READY, kernel-check oczekuje).
- **Makra rejestrów:** `Linear-Attention Transformers/AINew/Machine/CounterCopy.lean` (źródło zachowane, cel += źródło, scratch=0, output zachowany, exact fuel `5*n+2`; niezależny oracle z 6 regresjami).
- **Arytmetyka rejestrowa:** `Linear-Attention Transformers/AINew/Machine/CounterArithmetic.lean` (mnożenie przez powtarzane dodawanie; mnożna zachowana, mnożnik zużyty, wynik dodany do accumulator, scratch=0, exact fuel `b*(5*a+3)+1`; oracle z 6 regresjami).
- **Porównanie rejestrowe:** `Linear-Attention Transformers/AINew/Machine/CounterCompare.lean` (porównanie LT/EQ/GT bez niszczenia wejść, przywracanie scratch, piecewise exact fuel i wynik rejestrowy `Part`; oracle z 6 regresjami).
- **Odejmowanie nasycające:** `Linear-Attention Transformers/AINew/Machine/CounterSubtract.lean` (R0=`max(a-b,0)`, exact piecewise fuel, wynik `Part`; makro destrukcyjne; oracle 7 testów).
- **Minimum i maksimum:** `Linear-Attention Transformers/AINew/Machine/CounterMinMax.lean` (oba wyniki w jednym przebiegu, wejścia zużywane, akumulatory wynikowe addytywne, exact fuel `2*(a+b)+2`; oracle 7 testów).
- **Kompozycja fragmentów:** `Linear-Attention Transformers/AINew/Machine/CounterComposition.lean` (rozłączne etykiety/rejestry i transfer wyniku do kolejnego fragmentu).
- **Dokładny transfer:** `Linear-Attention Transformers/AINew/Machine/CounterCompositionLoop.lean` (formalny ślad `2*n+1`, stan po `2*n` i zachowanie rejestrów).
- **Kompozycja śladów:** `Linear-Attention Transformers/AINew/Machine/CounterCompositionLoop.lean` (`compose_steps_of_sequential_steps`, statusy `runFuel` i output w `runUntilHalt`).
- **Odwrotna symulacja:** `Linear-Attention Transformers/AINew/Machine/CounterCompositionLoop.lean` (`firstNamespaceTrace_iff_steps`, `steps_second_fragment_iff`, odwrotne klasyfikatory transferu i terminalna jednoznaczność pętli).
- **Pełna dekompozycja FIRST → SECOND:** `Linear-Attention Transformers/AINew/Machine/CounterCompositionLoop.lean` (`SequentialLinkedRun`, `SequentialLinkedRun.sound`, `steps_compose_decompose`; endpoint drugiej maszyny może być aktywny).
- **Dekompozycja wszystkich prefiksów:** `Linear-Attention Transformers/AINew/Machine/CounterCompositionLoop.lean` (`SequentialLinkedPrefix`, `SequentialLinkedPrefix.sound`, `steps_compose_prefix_decompose`; endpoint może być w FIRST, TRANSFER lub SECOND).
- **Konfiguracja projektu:** `Linear-Attention Transformers/lakefile.toml`, `Linear-Attention Transformers/lean-toolchain`, `Linear-Attention Transformers/AINew.lean`
- **Dokumentacja i roadmapa:** `Linear-Attention Transformers/docs/`, `Linear-Attention Transformers/roadmap1.md`
- **Testy i narzędzia:** `Linear-Attention Transformers/scripts/`
- **Status:** aktywny; Lean 4.33.0 build i kernel-check pozostają do wykonania.

## Konwencja dla kolejnych projektów

Każdy kolejny projekt dodawać jako bezpośredni katalog repozytorium:

```text
AI-New/
├── README.md
├── PROJECTS.md
├── Linear-Attention Transformers/
│   ├── README.md
│   ├── lakefile.toml
│   ├── lean-toolchain
│   ├── AINew.lean
│   ├── AINew/
│   ├── docs/
│   └── scripts/
└── Nazwa-Kolejnego-Projektu/
    ├── README.md
    ├── src/
    ├── tests/
    ├── docs/
    └── ...
```

Konfiguracje, zależności i narzędzia pozostają lokalne dla projektu. Nie przenosić ich na poziom główny, ponieważ mogłyby kolidować z innymi stosami technologicznymi.

- AI-New Gate 8: added Square arithmetic contract and explicit Cantor pairing branches; Lean kernel verification remains NOT RUN.
