from __future__ import annotations

import unittest

from scripts import counter_subtract_oracle as oracle


class CounterSubtractOracleTests(unittest.TestCase):
    def test_exact_budget_computes_saturating_difference(self) -> None:
        for left in range(41):
            for right in range(41):
                with self.subTest(left=left, right=right):
                    result = oracle.run_subtract(left, right, output=17)
                    self.assertEqual(result.status, oracle.Status.HALTED)
                    self.assertEqual(result.transitions, oracle.exact_fuel(left, right))
                    self.assertEqual(
                        result.configuration,
                        oracle.Configuration(
                            2, max(left - right, 0), max(right - left - 1, 0), 17
                        ),
                    )

    def test_one_short_budget_stops_at_exact_predecessor_state(self) -> None:
        for left in range(41):
            for right in range(41):
                result = oracle.run_subtract(
                    left, right, output=9,
                    fuel=oracle.exact_fuel(left, right) - 1,
                )
                self.assertEqual(result.status, oracle.Status.FUEL_EXHAUSTED)
                if right <= left:
                    expected = oracle.Configuration(0, left - right, 0, 9)
                else:
                    expected = oracle.Configuration(1, 0, right - left - 1, 9)
                self.assertEqual(result.configuration, expected)

    def test_exact_result_matches_natural_subtraction(self) -> None:
        for left in range(60):
            for right in range(60):
                result = oracle.run_subtract(left, right)
                self.assertEqual(result.configuration.left, left - right)
                self.assertEqual(result.configuration.left, max(left - right, 0))

    def test_unmatched_right_residual_is_exact(self) -> None:
        for left in range(30):
            for right in range(30):
                result = oracle.run_subtract(left, right)
                self.assertEqual(
                    result.configuration.right, max(right - left - 1, 0)
                )

    def test_emit_history_is_unchanged(self) -> None:
        for output in (0, 1, 17, 1000):
            result = oracle.run_subtract(23, 11, output=output)
            self.assertEqual(result.configuration.output, output)

    def test_invalid_operands_output_and_fuel_are_rejected(self) -> None:
        for invalid in (-1, True, 2.5):
            with self.subTest(value=invalid):
                with self.assertRaises(ValueError):
                    oracle.run_subtract(invalid, 2)
                with self.assertRaises(ValueError):
                    oracle.run_subtract(2, 3, fuel=invalid)
        for args in ((1, -2, 0), (False, 1, 0), (1, True, 0), (1, 2, -3)):
            with self.subTest(args=args):
                with self.assertRaises(ValueError):
                    oracle.run_subtract(args[0], args[1], output=args[2])

    def test_transition_graph_is_deterministic_and_halt_is_absorbing(self) -> None:
        for left in range(15):
            for right in range(15):
                initial = oracle.Configuration(0, left, right, 31)
                self.assertEqual(oracle.step(initial), oracle.step(initial))
        halted = oracle.Configuration(2, 7, 4, 13)
        self.assertIsNone(oracle.step(halted))
        result = oracle.run_fuel(halted, 0)
        self.assertEqual(result.status, oracle.Status.HALTED)
        self.assertEqual(result.configuration, halted)


if __name__ == "__main__":
    unittest.main(verbosity=2)
