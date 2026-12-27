from __future__ import annotations

import unittest
from fractions import Fraction

from scripts import math_property_oracle as oracle


class ExactRationalMathPropertyOracleTests(unittest.TestCase):
    def test_dimension_sweep_covers_dimensions_one_through_eight(self) -> None:
        result = oracle.verify_dimension_sweep()
        self.assertEqual(result["dimensions_checked"], 8)
        self.assertEqual(result["cases_checked"], 64)
        self.assertEqual(result["exact_identities_checked"], 768)

    def test_dimension_sweep_is_deterministic(self) -> None:
        first = oracle.verify_dimension_sweep(seed=1234, samples_per_dimension=3)
        second = oracle.verify_dimension_sweep(seed=1234, samples_per_dimension=3)
        self.assertEqual(first, second)
        self.assertEqual(first["cases_checked"], 24)
        self.assertEqual(first["exact_identities_checked"], 288)

    def test_invalid_dimension_bounds_are_rejected(self) -> None:
        for value in (0, 9, True, 1.5):
            with self.subTest(value=value):
                with self.assertRaises(ValueError):
                    oracle.verify_dimension_sweep(max_dimension=value)

    def test_normalized_read_requires_positive_denominator(self) -> None:
        with self.assertRaises(ValueError):
            oracle.normalized_read(((Fraction(2),),), (Fraction(0),), (Fraction(1),))


if __name__ == "__main__":
    unittest.main(verbosity=2)
