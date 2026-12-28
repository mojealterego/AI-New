from __future__ import annotations

import unittest

from scripts import counter_arithmetic_oracle as oracle


class CounterArithmeticOracleTests(unittest.TestCase):
    def test_exact_budget_computes_product_and_preserves_abi(self) -> None:
        for multiplicand in range(13):
            for multiplier in range(13):
                for accumulator in (0, 3, 17):
                    with self.subTest(
                        multiplicand=multiplicand,
                        multiplier=multiplier,
                        accumulator=accumulator,
                    ):
                        result = oracle.run_multiply(
                            multiplicand, multiplier, accumulator, output=29
                        )
                        expected_budget = multiplier * (5 * multiplicand + 3) + 1
                        self.assertEqual(result.status, oracle.Status.HALTED)
                        self.assertEqual(result.transitions, expected_budget)
                        self.assertEqual(
                            result.configuration,
                            oracle.Configuration(
                                7, multiplicand, 0,
                                accumulator + multiplicand * multiplier,
                                0, 29,
                            ),
                        )

    def test_one_short_budget_stops_before_outer_zero_branch(self) -> None:
        for multiplicand in range(10):
            for multiplier in range(10):
                accumulator = 7
                result = oracle.run_multiply(
                    multiplicand, multiplier, accumulator, output=5,
                    fuel=multiplier * (5 * multiplicand + 3),
                )
                self.assertEqual(result.status, oracle.Status.FUEL_EXHAUSTED)
                self.assertEqual(
                    result.configuration,
                    oracle.Configuration(
                        0, multiplicand, 0,
                        accumulator + multiplicand * multiplier, 0, 5,
                    ),
                )

    def test_multiplicand_is_preserved_and_multiplier_is_consumed(self) -> None:
        for multiplicand in range(20):
            for multiplier in range(15):
                result = oracle.run_multiply(multiplicand, multiplier, 11)
                self.assertEqual(result.configuration.multiplicand, multiplicand)
                self.assertEqual(result.configuration.multiplier, 0)
                self.assertEqual(result.configuration.scratch, 0)
                self.assertEqual(
                    result.configuration.accumulator,
                    11 + multiplicand * multiplier,
                )

    def test_zero_operand_boundaries(self) -> None:
        zero_multiplier = oracle.run_multiply(8, 0, 13, output=5)
        self.assertEqual(zero_multiplier.transitions, 1)
        self.assertEqual(
            zero_multiplier.configuration,
            oracle.Configuration(7, 8, 0, 13, 0, 5),
        )
        zero_multiplicand = oracle.run_multiply(0, 4, 13, output=5)
        self.assertEqual(zero_multiplicand.transitions, 13)
        self.assertEqual(
            zero_multiplicand.configuration,
            oracle.Configuration(7, 0, 0, 13, 0, 5),
        )

    def test_invalid_operands_registers_and_fuel_are_rejected(self) -> None:
        for invalid in (-1, True, 1.5):
            with self.subTest(value=invalid):
                with self.assertRaises(ValueError):
                    oracle.run_multiply(invalid, 2)
                with self.assertRaises(ValueError):
                    oracle.run_multiply(2, 3, fuel=invalid)
        for args in (
            (2, -1, 0, 0), (2, 1, -3, 0),
            (2, 1, 0, -4), (True, 1, 0, 0),
            (2, False, 0, 0), (2, 1, True, 0),
        ):
            with self.subTest(args=args):
                with self.assertRaises(ValueError):
                    oracle.run_multiply(*args)

    def test_transition_graph_is_deterministic_and_halt_is_absorbing(self) -> None:
        for multiplicand in range(7):
            for multiplier in range(7):
                state = oracle.Configuration(0, multiplicand, multiplier, 2, 0, 9)
                self.assertEqual(oracle.step(state), oracle.step(state))
        halted = oracle.Configuration(7, 3, 0, 12, 0, 8)
        self.assertIsNone(oracle.step(halted))
        result = oracle.run_fuel(halted, 0)
        self.assertEqual(result.status, oracle.Status.HALTED)
        self.assertEqual(result.configuration, halted)


if __name__ == "__main__":
    unittest.main(verbosity=2)
