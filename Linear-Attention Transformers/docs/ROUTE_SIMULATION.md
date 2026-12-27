# Independent Route-A / Route-B simulation

## Purpose

`scripts/route_simulation.py` is a standard-library-only executable oracle for checking the discrete counter-machine/token contract and the abstract score formulas used by Route A and Route B.

It complements the Lean development while a Lean 4.33.0 toolchain is unavailable. It is not a Lean parser, elaborator, kernel checker, or implementation of the actual attention/FFN tensor kernels.

## Run

From the repository root:

```sh
python3 scripts/route_simulation.py
python3 -m unittest discover -s scripts/tests -p "test_*.py" -v
```

The simulator accepts optional finite-space bounds:

```sh
python3 scripts/route_simulation.py \
  --counter-count 2 \
  --label-count 2 \
  --counter-max 1 \
  --decrement-max 1 \
  --memory-writes 128
```

## Default exhaustive scope

The default configuration exhausts:

- every instruction table over two counters and two labels, for both possible start labels: **450 machines**;
- every active label and counter store with values in `{0, 1}`: **3,600 configurations**;
- every candidate token in the finite vocabulary, checking Route-A score strictness and Route-B score strictness over all decrement stores in `{0, 1}²`: **13,440 Route-B score states** and **188,160 candidate-score comparisons**;
- exact counter-machine transition versus the generated token followed by token application;
- the one-hot `alpha = 1`, `beta = 1/2` delta-memory recurrence for both heads, preserving `increments = counter + decrements`, the Route-B decision bound and its sign for zero/positive counters over **129 checkpoints**.

The test module adds dedicated cases for BOS/input prompt behavior, emit output counting, illegal decrements and invalid machine parameters. Two further regression tests cover truncated/invalid instruction tuples, invalid machine configurations, malformed operations, undersized counter stores, boolean indices and invalid simulator dimensions. These invalid inputs must fail through explicit `ValueError` validation rather than leaking `IndexError`, `TypeError` or `NameError`. The Route-B decision test also checks all 16,641 pairs `(counter, decrements)` with both values from 0 through 128.

## Interpretation

A PASS establishes only that the independent model agrees with its encoded finite specification over the enumerated state space. In addition to the Python implementation, a separately reimplemented JavaScript oracle using exact `BigInt` dyadic numerators was executed as a cross-language check: it independently reproduced the same 450-machine, 3,600-configuration, 13,440 Route-B-state and 188,160 candidate-score totals, plus 129 exact delta-memory checkpoints. This cross-language run does not execute or syntax-check the committed Python module. It does not establish:

- theorem validity or proof-term kernel acceptance;
- correctness of Lean elaboration or Mathlib APIs;
- correctness of the concrete Transformer, attention, delta-update or FFN implementation beyond the abstract equations represented here;
- correctness for unbounded counters, arbitrary machine sizes, or all possible execution histories.

Gate 0 still requires the pinned Lean 4.33.0 / Mathlib clean build. The formal proof gate still requires the separate proof-dependency and axiom audit. The finite simulator is supporting evidence, not a replacement for either gate.
