# Rejestr projektów

Repozytorium `AI-New` obsługuje wiele niezależnych projektów. Rejestr jest jedynym centralnym spisem katalogów projektowych.

## Aktywne projekty

### Linear-Attention Transformers

- **Katalog:** `Linear-Attention Transformers/`
- **README:** [Linear-Attention Transformers/README.md](Linear-Attention%20Transformers/README.md)
- **Kod formalny:** `AINew/`
- **Konfiguracja projektu:** `lakefile.toml`, `lean-toolchain`, `AINew.lean`
- **Dokumentacja i roadmapa:** `docs/`, `roadmap1.md`
- **Testy i narzędzia:** `scripts/`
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
