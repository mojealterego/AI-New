from __future__ import annotations

import unittest

from scripts import counter_compare_oracle as oracle


class CounterCompareOracleTests(unittest.TestCase):
    def test_exact_budget_preserves_inputs_and_returns_comparison_code(self) -> None:
        for left in range(25):
            for right in range(25):
                for scratch_left in range(4):
                    for scratch_right in range(4):
                        with self.subTest(
                            left=left,
                            right=right,
                            scratch_left=scratch_left,
                            scratch_right=scratch_right,
                        ):
                            result = oracle.run_compare(
                                left,
                                right,
                                scratch_left=scratch_left,
                                scratch_right=scratch_right,
                                output=31,
                            )
                            expected = oracle.Configuration(
                                14,
                                left + scratch_left,
                                right + scratch_right,
                                0,
                                0,
                                oracle.result_code(left, right),
                                31,
                                0,
                            )
                            self.assertEqual(result.status, oracle.Status.HALTED)
                            self.assertEqual(
                                result.transitions,
                                oracle.comparison_fuel(
                                    left, right, scratch_left, scratch_right
                                ),
                            )
                            self.assertEqual(result.configuration, expected)

    def test_one_short_budget_stops_before_final_left_zero_test(self) -> None:
        for left in range(16):
            for right in range(16):
                result = oracle.run_compare(
                    left,
                    right,
                    scratch_left=2,
                    scratch_right=3,
                    output=7,
                    fuel=oracle.comparison_fuel(left, right, 2, 3) - 1,
                )
                self.assertEqual(result.status, oracle.Status.FUEL_EXHAUSTED)
                self.assertEqual(
                    result.configuration,
                    oracle.Configuration(
                        12,
                        left + 2,
                        right + 3,
                        0,
                        0,
                        oracle.result_code(left, right),
                        7,
                        0,
                    ),
                )

    def test_all_three_ordering_outcomes(self) -> None:
        for left in range(30):
            for right in range(30):
                result = oracle.run_compare(left, right)
                expected = 0 if left < right else 2 if right < left else 1
                self.assertEqual(result.configuration.result, expected)

    def test_scratch_contents_are_restored_into_each_input(self) -> None:
        for scratch_left in range(12):
            for scratch_right in range(12):
                result = oracle.run_compare(
                    4, 9, scratch_left=scratch_left, scratch_right=scratch_right
                )
                self.assertEqual(result.configuration.left, 4 + scratch_left)
                self.assertEqual(result.configuration.right, 9 + scratch_right)
                self.assertEqual(result.configuration.scratch_left, 0)
                self.assertEqual(result.configuration.scratch_right, 0)

    def test_invalid_operands_scratch_and_fuel_are_rejected(self) -> None:
        for invalid in (-1, True, 2.5):
            with self.subTest(value=invalid):
                with self.assertRaises(ValueError):
                    oracle.run_compare(invalid, 1)
                with self.assertRaises(ValueError):
                    oracle.run_compare(1, 2, fuel=invalid)
        for args in (
            (1, -1), (False, 1), (1, True)
        ):
            with self.subTest(args=args):
                with self.assertRaises(ValueError):
                    oracle.run_compare(*args)
        with self.assertRaises(ValueError):
            oracle.run_compare(1, 2, scratch_left=-1)
        with self.assertRaises(ValueError):
            oracle.run_compare(1, 2, scratch_right=True)
        with self.assertRaises(ValueError):
            oracle.run_fuel(
                oracle.Configuration(0, 1, 2, 0, 0, 0, 0, 1), 1
            )

    def test_transition_graph_is_deterministic_and_halt_is_absorbing(self) -> None:
        for left in range(10):
            for right in range(10):
                initial = oracle.Configuration(0, left, right, 0, 0, 0, 5, 0)
                self.assertEqual(oracle.step(initial), oracle.step(initial))
        halted = oracle.Configuration(14, 8, 3, 0, 0, 2, 11, 0)
        self.assertIsNone(oracle.step(halted))
        result = oracle.run_fuel(halted, 0)
        self.assertEqual(result.status, oracle.Status.HALTED)
        self.assertEqual(result.configuration, halted)


if __name__ == "__main__":
    unittest.main(verbosity=2)
