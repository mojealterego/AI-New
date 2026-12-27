# Exact-rational property oracle

## Purpose

scripts/math_property_oracle.py independently evaluates the algebraic identities represented by AINew/Model/LinearAttention.lean. It uses only Python's standard library and fractions.Fraction; no floating-point arithmetic is used. It is an executable property oracle, not a Lean parser, elaborator, theorem prover, or kernel checker.

## Reproduction

    python3 scripts/math_property_oracle.py
    python3 -m unittest scripts.tests.test_math_property_oracle -v
    python3 -O scripts/math_property_oracle.py

The default run uses seed 20261227, key dimensions 1 through 8, eight generated samples per key dimension, and value dimensions that independently cover 1 through 8 as well. It evaluates 64 cases and 768 exact identities.

## Properties checked

For generated rational vectors and matrices, the oracle checks:

1. Rank-one outer-product read: (v kᵀ)q = v(kᵀq).
2. A zero query produces a zero read; a one-hot query selects exactly one matrix column.
3. Recurrent accumulation and the parallel sum produce the same read.
4. One additive write decomposes into the prior read plus the new key-query contribution.
5. The key-sum normalizer changes by exactly kᵀq.
6. The normalized read after one additive write agrees with the exact numerator/denominator decomposition, with a strictly positive denominator.
7. The dense delta update agrees with its independently expanded scalar expression.
8. Zero write strength leaves only the decay-scaled state; zero decay leaves only the scaled outer product.
9. A one-hot delta write interpolates only the selected column, and write strength 1 overwrites that column exactly.

The tests also reject unsupported dimensions, booleans masquerading as integer dimensions, non-deterministic seeds, and normalized reads with a non-positive denominator. A mutation regression confirms that removing the dense delta cross-term or keeping the old normalized-read denominator changes the result.

## Verification boundary

The committed oracle and its five unit tests were executed locally on Python 3.13.5. The exact committed file contents were compared by Git blob SHA to the local files before this record was written. The property test module returned 5/5 PASS; the standalone run returned PASS for 8 dimensions, 64 cases and 768 identities; the optimized (python -O) run also passed; both files passed py_compile.

This is evidence for the independent Python evaluator only. At this checkpoint the full suite contained 41 methods and was not run as one command. The subsequent counter-machine addition brought the repository total to 52 methods; that full suite also remains unrun. This does not establish that the Lean declarations elaborate or pass the Lean kernel. Gate 0 remains BLOCKED until the complete test suite and a clean build execute with the pinned Lean 4.33.0 / Mathlib revision.
