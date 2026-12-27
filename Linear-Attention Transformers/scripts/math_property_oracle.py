#!/usr/bin/env python3
"""Deterministic exact-rational property oracle for the AI-New math core.

This executable independently evaluates the finite algebraic identities in
AINew.Model.LinearAttention. It is not a Lean parser or proof checker.
"""
from __future__ import annotations

import argparse
import random
from fractions import Fraction
from math import gcd

Rational = Fraction
Vector = tuple[Rational, ...]
Matrix = tuple[tuple[Rational, ...], ...]
Entry = tuple[Vector, Vector]  # (key, value)


def dot(left: Vector, right: Vector) -> Rational:
    if len(left) != len(right):
        raise ValueError("dot-product dimensions differ")
    return sum((x * y for x, y in zip(left, right, strict=True)), Fraction(0))


def matvec(matrix: Matrix, vector: Vector) -> Vector:
    if any(len(row) != len(vector) for row in matrix):
        raise ValueError("matrix/vector dimensions differ")
    return tuple(dot(row, vector) for row in matrix)


def outer(value: Vector, key: Vector) -> Matrix:
    return tuple(tuple(v * k for k in key) for v in value)


def add_vectors(left: Vector, right: Vector) -> Vector:
    if len(left) != len(right):
        raise ValueError("vector dimensions differ")
    return tuple(a + b for a, b in zip(left, right, strict=True))


def add_matrices(left: Matrix, right: Matrix) -> Matrix:
    if len(left) != len(right) or any(len(a) != len(b) for a, b in zip(left, right, strict=True)):
        raise ValueError("matrix dimensions differ")
    return tuple(add_vectors(a, b) for a, b in zip(left, right, strict=True))


def zero_matrix(value_dim: int, key_dim: int) -> Matrix:
    return tuple(tuple(Fraction(0) for _ in range(key_dim)) for _ in range(value_dim))


def recurrent_state(entries: tuple[Entry, ...], value_dim: int, key_dim: int) -> Matrix:
    state = zero_matrix(value_dim, key_dim)
    for key, value in entries:
        if len(key) != key_dim or len(value) != value_dim:
            raise ValueError("entry dimensions differ from memory dimensions")
        state = add_matrices(state, outer(value, key))
    return state


def parallel_read(entries: tuple[Entry, ...], query: Vector, value_dim: int) -> Vector:
    result = tuple(Fraction(0) for _ in range(value_dim))
    for key, value in entries:
        if len(key) != len(query) or len(value) != value_dim:
            raise ValueError("entry dimensions differ from read dimensions")
        contribution = tuple(value_i * dot(key, query) for value_i in value)
        result = add_vectors(result, contribution)
    return result


def linear_write(state: Matrix, key_sum: Vector, key: Vector, value: Vector) -> tuple[Matrix, Vector]:
    if len(state) != len(value) or any(len(row) != len(key) for row in state) or len(key_sum) != len(key):
        raise ValueError("linear-write dimensions differ")
    return add_matrices(state, outer(value, key)), add_vectors(key_sum, key)


def normalizer(key_sum: Vector, query: Vector) -> Rational:
    return dot(key_sum, query)


def normalized_read(state: Matrix, key_sum: Vector, query: Vector) -> Vector:
    denominator = normalizer(key_sum, query)
    if denominator <= 0:
        raise ValueError("normalized read requires a strictly positive normalizer")
    return tuple(value / denominator for value in matvec(state, query))


def delta_write(decay: Rational, strength: Rational, state: Matrix,
                 key: Vector, value: Vector) -> Matrix:
    if len(state) != len(value) or any(len(row) != len(key) for row in state):
        raise ValueError("delta-write dimensions differ")
    key_dim = len(key)
    rows: list[tuple[Rational, ...]] = []
    for row_index, row in enumerate(state):
        output_row = []
        for column in range(key_dim):
            contracted = sum(
                (row[inner] * ((Fraction(1) if inner == column else Fraction(0))
                               - strength * key[inner] * key[column])
                 for inner in range(key_dim)),
                Fraction(0),
            )
            output_row.append(decay * contracted + strength * value[row_index] * key[column])
        rows.append(tuple(output_row))
    return tuple(rows)


def _require(condition: bool, identity: str) -> None:
    """Keep oracle checks active even when Python runs with optimization enabled."""
    if not condition:
        raise AssertionError(f"exact-rational identity failed: {identity}")


def _sample(rng: random.Random, *, positive: bool = False) -> Rational:
    numerator = rng.randint(1, 7) if positive else rng.randint(-7, 7)
    denominator = rng.randint(1, 7)
    return Fraction(numerator, denominator)


def verify_dimension_sweep(seed: int = 20261227, max_dimension: int = 8,
                           samples_per_dimension: int = 8) -> dict[str, int]:
    """Check exact identities over deterministic rational samples for dimensions 1..N."""
    if type(seed) is not int:
        raise ValueError("seed must be an integer")
    if type(max_dimension) is not int or not 1 <= max_dimension <= 8:
        raise ValueError("max_dimension must be an integer in [1, 8]")
    if type(samples_per_dimension) is not int or samples_per_dimension < 1:
        raise ValueError("samples_per_dimension must be a positive integer")

    rng = random.Random(seed)
    cases = 0
    identities = 0
    value_dimensions: set[int] = set()
    multiplier = 2
    while gcd(multiplier, max_dimension) != 1:
        multiplier += 1
    for key_dim in range(1, max_dimension + 1):
        value_dim = ((key_dim * multiplier - 1) % max_dimension) + 1
        value_dimensions.add(value_dim)
        for _ in range(samples_per_dimension):
            key = tuple(_sample(rng) for _ in range(key_dim))
            query = tuple(_sample(rng) for _ in range(key_dim))
            value = tuple(_sample(rng) for _ in range(value_dim))
            state = tuple(
                tuple(_sample(rng) for _ in range(key_dim))
                for _ in range(value_dim)
            )
            key_sum = tuple(_sample(rng, positive=True) for _ in range(key_dim))
            positive_key = tuple(_sample(rng, positive=True) for _ in range(key_dim))
            positive_query = tuple(_sample(rng, positive=True) for _ in range(key_dim))
            entries = tuple(
                (
                    tuple(_sample(rng) for _ in range(key_dim)),
                    tuple(_sample(rng) for _ in range(value_dim)),
                )
                for _ in range(3)
            )

            # Rank-one read identity: (v k^T) q = v (k^T q).
            rank_one_read = matvec(outer(value, key), query)
            _require(rank_one_read == tuple(v * dot(key, query) for v in value), "rank-one read")
            identities += 1

            # The zero query yields the zero vector, and a one-hot query selects one column.
            zero_query = tuple(Fraction(0) for _ in range(key_dim))
            _require(
                matvec(state, zero_query) == tuple(Fraction(0) for _ in range(value_dim)),
                "zero-query read",
            )
            selected_column = rng.randrange(key_dim)
            one_hot_query = tuple(
                Fraction(1) if column == selected_column else Fraction(0)
                for column in range(key_dim)
            )
            _require(
                matvec(state, one_hot_query) == tuple(row[selected_column] for row in state),
                "one-hot query column selection",
            )
            identities += 2

            # Recurrent accumulation and parallel sum are equal exactly.
            folded = recurrent_state(entries, value_dim, key_dim)
            _require(matvec(folded, query) == parallel_read(entries, query, value_dim), "recurrent/parallel read")
            identities += 1

            # One additive write decomposes into the prior read plus one contribution.
            written_state, written_key_sum = linear_write(state, key_sum, key, value)
            before_read = matvec(state, query)
            after_read = matvec(written_state, query)
            expected_after = tuple(
                before + value_i * dot(key, query)
                for before, value_i in zip(before_read, value, strict=True)
            )
            _require(after_read == expected_after, "additive read decomposition")
            identities += 1

            # The normalizer changes by exactly key dot query.
            _require(
                normalizer(written_key_sum, query) == normalizer(key_sum, query) + dot(key, query),
                "normalizer additive update",
            )
            identities += 1

            # Normalized read has a positive denominator by construction here.
            positive_written_state, positive_written_sum = linear_write(
                state, key_sum, positive_key, value
            )
            before_denominator = normalizer(key_sum, positive_query)
            after_denominator = normalizer(positive_written_sum, positive_query)
            _require(before_denominator > 0 and after_denominator > 0, "positive normalizer precondition")
            before_normalized = normalized_read(state, key_sum, positive_query)
            after_normalized = normalized_read(
                positive_written_state, positive_written_sum, positive_query
            )
            expected_normalized = tuple(
                (before_normalized_i * before_denominator
                 + value_i * dot(positive_key, positive_query)) / after_denominator
                for before_normalized_i, value_i in zip(before_normalized, value, strict=True)
            )
            _require(after_normalized == expected_normalized, "normalized read decomposition")
            identities += 1

            # Dense delta update agrees with its expanded scalar expression.
            alpha = _sample(rng)
            beta = _sample(rng)
            dense_delta = delta_write(alpha, beta, state, key, value)
            expanded_delta = tuple(
                tuple(
                    alpha * state[row_index][column]
                    - alpha * beta * dot(state[row_index], key) * key[column]
                    + beta * value[row_index] * key[column]
                    for column in range(key_dim)
                )
                for row_index in range(value_dim)
            )
            _require(dense_delta == expanded_delta, "dense delta expanded identity")
            identities += 1

            # Delta-rule zero-strength and zero-decay boundary identities.
            alpha = _sample(rng)
            beta = _sample(rng)
            _require(
                delta_write(alpha, Fraction(0), state, key, value) == tuple(
                    tuple(alpha * x for x in row) for row in state
                ),
                "zero-strength delta boundary",
            )
            identities += 1
            _require(
                delta_write(Fraction(0), beta, state, key, value) == tuple(
                    tuple(beta * value_i * key_i for key_i in key) for value_i in value
                ),
                "zero-decay delta boundary",
            )
            identities += 1

            # One-hot key with alpha=1 interpolates one selected column only.
            selected = rng.randrange(key_dim)
            one_hot = tuple(Fraction(1) if i == selected else Fraction(0)
                            for i in range(key_dim))
            interpolated = delta_write(Fraction(1), beta, state, one_hot, value)
            for row_index in range(value_dim):
                for column in range(key_dim):
                    expected = (
                        (1 - beta) * state[row_index][selected] + beta * value[row_index]
                        if column == selected else state[row_index][column]
                    )
                    _require(interpolated[row_index][column] == expected, "one-hot delta interpolation")
            identities += 1

            # At beta=1, the selected one-hot column is overwritten exactly.
            overwritten = delta_write(Fraction(1), Fraction(1), state, one_hot, value)
            for row_index in range(value_dim):
                for column in range(key_dim):
                    expected = value[row_index] if column == selected else state[row_index][column]
                    _require(overwritten[row_index][column] == expected, "one-hot delta overwrite")
            identities += 1
            cases += 1

    return {
        "seed": seed,
        "dimensions_checked": max_dimension,
        "value_dimensions_checked": len(value_dimensions),
        "cases_checked": cases,
        "exact_identities_checked": identities,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seed", type=int, default=20261227)
    parser.add_argument("--max-dimension", type=int, default=8)
    parser.add_argument("--samples-per-dimension", type=int, default=8)
    args = parser.parse_args()
    result = verify_dimension_sweep(args.seed, args.max_dimension, args.samples_per_dimension)
    print("Exact-rational math property oracle: PASS")
    for key, value in result.items():
        print(f"{key}: {value}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
