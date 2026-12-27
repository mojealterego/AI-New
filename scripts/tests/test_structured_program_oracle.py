from __future__ import annotations

import unittest

from scripts import structured_program_oracle as oracle


class StructuralProgramOracleTests(unittest.TestCase):
    def test_mathlib_pairing_function_round_trips(self) -> None:
        for left in range(65):
            for right in range(65):
                code = oracle.nat_pair(left, right)
                self.assertEqual(oracle.nat_unpair(code), (left, right))
        for code in range(4_225):
            self.assertEqual(
                oracle.nat_pair(*oracle.nat_unpair(code)),
                code,
            )

    def test_zero_successor_and_both_projections(self) -> None:
        code = oracle.nat_pair(17, 29)
        self.assertEqual(oracle.evaluate(oracle.ZERO, code).value, 0)
        self.assertEqual(oracle.evaluate(oracle.SUCC, 41).value, 42)
        self.assertEqual(oracle.evaluate(oracle.LEFT, code).value, 17)
        self.assertEqual(oracle.evaluate(oracle.RIGHT, code).value, 29)

    def test_pairing_and_composition_order(self) -> None:
        pair_program = oracle.Pair(oracle.ZERO, oracle.SUCC)
        result = oracle.evaluate(pair_program, 12)
        self.assertEqual(result.status, oracle.Status.VALUE)
        self.assertEqual(result.value, oracle.nat_pair(0, 13))

        compose_succ_zero = oracle.Compose(oracle.SUCC, oracle.ZERO)
        compose_zero_succ = oracle.Compose(oracle.ZERO, oracle.SUCC)
        self.assertEqual(
            oracle.evaluate(compose_succ_zero, 77).value,
            1,
        )
        self.assertEqual(
            oracle.evaluate(compose_zero_succ, 77).value,
            0,
        )

    def test_projection_pair_composition_is_identity(self) -> None:
        pair_projections = oracle.Pair(oracle.LEFT, oracle.RIGHT)
        identity = oracle.Compose(oracle.LEFT, pair_projections)
        for value in range(256):
            result = oracle.evaluate(identity, value)
            self.assertEqual(result.status, oracle.Status.VALUE)
            self.assertEqual(result.value, value)

    def test_primitive_recursion_uses_encoded_base_and_step_arguments(self) -> None:
        base = oracle.Compose(oracle.SUCC, oracle.LEFT)
        previous = oracle.Compose(
            oracle.RIGHT,
            oracle.RIGHT,
        )
        step = oracle.Compose(oracle.SUCC, previous)
        addition_with_one = oracle.PrimitiveRecursion(base, step)

        for left in range(9):
            for count in range(9):
                argument = oracle.nat_pair(left, count)
                result = oracle.evaluate(addition_with_one, argument)
                self.assertEqual(result.status, oracle.Status.VALUE)
                self.assertEqual(result.value, left + count + 1)

    def test_mu_returns_the_least_zero_of_the_right_projection(self) -> None:
        minimization = oracle.Mu(oracle.RIGHT)
        for left in range(32):
            result = oracle.evaluate(
                minimization,
                left,
                mu_limit=8,
            )
            self.assertEqual(result.status, oracle.Status.VALUE)
            self.assertEqual(result.value, 0)

    def test_mu_search_limit_is_not_reported_as_divergence(self) -> None:
        no_zero = oracle.Compose(oracle.SUCC, oracle.RIGHT)
        minimization = oracle.Mu(no_zero)
        result = oracle.evaluate(minimization, 5, mu_limit=20)
        self.assertEqual(result.status, oracle.Status.SEARCH_LIMIT)
        self.assertIsNone(result.value)
        self.assertEqual(result.steps, 1 + 21 * 3)

    def test_fuel_exhaustion_and_invalid_inputs_are_explicit(self) -> None:
        recursion = oracle.PrimitiveRecursion(
            oracle.ZERO,
            oracle.Compose(oracle.SUCC, oracle.RIGHT),
        )
        result = oracle.evaluate(
            recursion,
            oracle.nat_pair(0, 50),
            fuel=5,
        )
        self.assertEqual(result.status, oracle.Status.FUEL_EXHAUSTED)
        self.assertIsNone(result.value)

        for argument in (-1, True, 1.5):
            with self.subTest(argument=argument):
                with self.assertRaises(ValueError):
                    oracle.evaluate(oracle.ZERO, argument)
        for fuel in (-1, True, 1.5):
            with self.subTest(fuel=fuel):
                with self.assertRaises(ValueError):
                    oracle.evaluate(oracle.ZERO, 0, fuel=fuel)
        for limit in (-1, True, 1.5):
            with self.subTest(mu_limit=limit):
                with self.assertRaises(ValueError):
                    oracle.evaluate(oracle.ZERO, 0, mu_limit=limit)


if __name__ == "__main__":
    unittest.main(verbosity=2)
