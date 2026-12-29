from __future__ import annotations

import unittest

from scripts import counter_minmax_oracle as oracle


class CounterMinMaxOracleTests(unittest.TestCase):
    def test_exact_budget_computes_both_extrema(self) -> None:
        for left in range(41):
            for right in range(41):
                for minimum, maximum in ((0, 0), (3, 7)):
                    with self.subTest(left=left, right=right, minimum=minimum, maximum=maximum):
                        result = oracle.run_min_max(
                            left, right, minimum=minimum, maximum=maximum, output=19
                        )
                        self.assertEqual(result.status, oracle.Status.HALTED)
                        self.assertEqual(result.transitions, 2 * (left + right) + 2)
                        self.assertEqual(
                            result.configuration,
                            oracle.Configuration(
                                8, 0, 0, minimum + min(left, right),
                                maximum + max(left, right), 19
                            ),
                        )

    def test_one_short_budget_stops_at_exact_controller_predecessor(self) -> None:
        for left in range(25):
            for right in range(25):
                result = oracle.run_min_max(
                    left, right, output=5, fuel=oracle.exact_fuel(left, right) - 1
                )
                self.assertEqual(result.status, oracle.Status.FUEL_EXHAUSTED)
                final = result.configuration
                if left == 0:
                    expected = oracle.Configuration(4, 0, right, 0, 0, 5)
                elif right == 0:
                    expected = oracle.Configuration(7, left - 1, 0, 0, 1, 5)
                else:
                    # The final paired iteration returns to label 0 before its zero-test.
                    expected = oracle.Configuration(0, 0, 0, min(left, right), min(left, right), 5)
                self.assertEqual(final, expected)

    def test_minimum_and_maximum_match_builtin_arithmetic(self) -> None:
        for left in range(61):
            for right in range(61):
                result = oracle.run_min_max(left, right)
                self.assertEqual(result.configuration.minimum, min(left, right))
                self.assertEqual(result.configuration.maximum, max(left, right))

    def test_both_inputs_are_consumed_and_accumulators_are_additive(self) -> None:
        for left in range(30):
            for right in range(30):
                result = oracle.run_min_max(left, right, minimum=4, maximum=9)
                self.assertEqual(result.configuration.left, 0)
                self.assertEqual(result.configuration.right, 0)
                self.assertEqual(result.configuration.minimum, 4 + min(left, right))
                self.assertEqual(result.configuration.maximum, 9 + max(left, right))

    def test_zero_operand_boundaries(self) -> None:
        for value in range(30):
            left_zero = oracle.run_min_max(0, value)
            right_zero = oracle.run_min_max(value, 0)
            self.assertEqual(left_zero.configuration.minimum, 0)
            self.assertEqual(left_zero.configuration.maximum, value)
            self.assertEqual(right_zero.configuration.minimum, 0)
            self.assertEqual(right_zero.configuration.maximum, value)

    def test_invalid_operands_accumulators_output_and_fuel_are_rejected(self) -> None:
        for invalid in (-1, True, 2.5):
            with self.subTest(value=invalid):
                with self.assertRaises(ValueError):
                    oracle.run_min_max(invalid, 2)
                with self.assertRaises(ValueError):
                    oracle.run_min_max(2, 3, fuel=invalid)
        for args in ((1, -2, 0, 0, 0), (1, 2, -1, 0, 0),
                     (1, 2, 0, True, 0), (1, 2, 0, 0, -1)):
            with self.subTest(args=args):
                with self.assertRaises(ValueError):
                    oracle.run_min_max(args[0], args[1], minimum=args[2],
                                       maximum=args[3], output=args[4])

    def test_transition_graph_is_deterministic_and_halt_is_absorbing(self) -> None:
        for left in range(12):
            for right in range(12):
                initial = oracle.Configuration(0, left, right, 0, 0, 23)
                self.assertEqual(oracle.step(initial), oracle.step(initial))
        halted = oracle.Configuration(8, 3, 4, 7, 9, 11)
        self.assertIsNone(oracle.step(halted))
        result = oracle.run_fuel(halted, 0)
        self.assertEqual(result.status, oracle.Status.HALTED)
        self.assertEqual(result.configuration, halted)


if __name__ == "__main__":
    unittest.main(verbosity=2)
