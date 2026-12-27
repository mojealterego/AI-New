from __future__ import annotations

import unittest
from fractions import Fraction

from scripts import math_property_oracle as oracle


class ExactRationalMathPropertyOracleTests(unittest.TestCase):
    def test_dimension_sweep_covers_dimensions_one_through_eight(self) -> None:
        result = oracle.verify_dimension_sweep()
        self.assertEqual(result["dimensions_checked"], 8)
        self.assertEqual(result["value_dimensions_checked"], 8)
        self.assertEqual(result["cases_checked"], 64)
        self.assertEqual(result["exact_identities_checked"], 768)

    def test_dimension_sweep_is_deterministic(self) -> None:
        first = oracle.verify_dimension_sweep(seed=1234, max_dimension=3, samples_per_dimension=3)
        second = oracle.verify_dimension_sweep(seed=1234, max_dimension=3, samples_per_dimension=3)
        self.assertEqual(first, second)
        self.assertEqual(first["value_dimensions_checked"], 3)
        self.assertEqual(first["cases_checked"], 9)
        self.assertEqual(first["exact_identities_checked"], 108)

    def test_invalid_dimension_bounds_are_rejected(self) -> None:
        for value in (0, 9, True, 1.5):
            with self.subTest(value=value):
                with self.assertRaises(ValueError):
                    oracle.verify_dimension_sweep(max_dimension=value)

    def test_known_delta_and_normalizer_mutations_are_detected(self) -> None:
        state = ((Fraction(2), Fraction(3)), (Fraction(5), Fraction(7)))
        key = (Fraction(1), Fraction(2))
        value = (Fraction(4), Fraction(6))
        correct_delta = oracle.delta_write(Fraction(1), Fraction(1, 2), state, key, value)
        mutant_without_cross_term = tuple(
            tuple(state[row][column] + Fraction(1, 2) * value[row] * key[column]
                  for column in range(2))
            for row in range(2)
        )
        self.assertNotEqual(correct_delta, mutant_without_cross_term)

        old_sum = (Fraction(1), Fraction(1))
        query = (Fraction(1), Fraction(2))
        write_key = (Fraction(1), Fraction(1))
        write_value = (Fraction(3), Fraction(4))
        written_state, written_sum = oracle.linear_write(state, old_sum, write_key, write_value)
        correct_normalized = oracle.normalized_read(written_state, written_sum, query)
        stale_denominator = oracle.normalizer(old_sum, query)
        mutant_stale_denominator = tuple(
            item / stale_denominator for item in oracle.matvec(written_state, query)
        )
        self.assertNotEqual(correct_normalized, mutant_stale_denominator)

    def test_normalized_read_requires_positive_denominator(self) -> None:
        with self.assertRaises(ValueError):
            oracle.normalized_read(((Fraction(2),),), (Fraction(0),), (Fraction(1),))


if __name__ == "__main__":
    unittest.main(verbosity=2)
