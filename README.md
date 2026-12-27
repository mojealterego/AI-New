# AI-New — workspace wielu projektów

To repozytorium jest kontenerem na **wiele niezależnych projektów**. Każdy projekt ma własny katalog na poziomie głównym oraz własny kod, konfigurację narzędzi, testy, dokumentację i roadmapę.

## Projekty

| Katalog | Projekt | Zakres |
|---|---|---|
| [Linear-Attention Transformers/](Linear-Attention%20Transformers/README.md) | Linear-Attention Transformers (AI-New) | Formalizacja transformerów z liniową uwagą, Lean 4.33.0, Mathlib, maszyny licznikowe i most Minsky'ego. |

Szczegółowy rejestr znajduje się w [PROJECTS.md](PROJECTS.md).

## Zasady organizacji repozytorium

1. Każdy nowy, niezależny projekt otrzymuje osobny katalog główny: `Nazwa-Projektu/`.
2. Kod, konfiguracje, zależności, testy, dokumentacja, artefakty i roadmapa pozostają wewnątrz katalogu danego projektu.
3. Nie współdzielić `lakefile.toml`, `lean-toolchain`, `package.json`, środowisk ani skryptów pomiędzy projektami bez jawnego kontraktu.
4. Każdy projekt ma własny README z instrukcją budowania i testowania.
5. Pliki na poziomie głównym są przeznaczone wyłącznie do indeksu repozytorium, rejestru projektów i zasad organizacyjnych.

## Uruchamianie Linear-Attention Transformers

Z katalogu głównego repozytorium:

```sh
cd "Linear-Attention Transformers"
python3 -m unittest discover -s scripts/tests -p "test_*.py" -v
sh scripts/verify.sh
```

Druga komenda wykonuje testy i audyt źródeł, a następnie wymaga Lean/Lake 4.33.0 oraz pobrania cache Mathlib. Szczegóły i aktualne ograniczenia są w [README projektu](Linear-Attention%20Transformers/README.md) oraz jego `docs/VERIFICATION_STATUS.md`.

## Zasada dalszych prac

Dalsze zmiany dotyczące transformerów z liniową uwagą należy wykonywać wyłącznie w katalogu `Linear-Attention Transformers/`. Kolejne projekty dodawać jako osobne katalogi obok niego.
