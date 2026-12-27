from __future__ import annotations

import unittest

from scripts import counter_copy_oracle as oracle


class CounterCopyOracleTests(unittest.TestCase):
    def test_exact_budget_preserves_source_and_clears_scratch(self) -> None:
        for source in range(34):
            for destination in (0, 1, 7, 19):
                with self.subTest(source=source, destination=destination):
                    result = oracle.run_copy(source, destination, output=23)
                    self.assertEqual(result.status, oracle.Status.HALTED)
                    self.assertEqual(result.transitions, 5 * source + 2)
                    self.assertEqual(
                        result.configuration,
                        oracle.Configuration(
                            5, source, destination + source, 0, 23
                        ),
                    )

    def test_one_short_budget_stops_before_final_zero_branch(self) -> None:
        for source in range(34):
            result = oracle.run_copy(
                source, 11, output=5, fuel=5 * source + 1
            )
            self.assertEqual(result.status, oracle.Status.FUEL_EXHAUSTED)
            self.assertEqual(result.transitions, 5 * source + 1)
            self.assertEqual(
                result.configuration,
                oracle.Configuration(3, source, 11 + source, 0, 5),
            )

    def test_destination_is_additive_for_arbitrary_initial_values(self) -> None:
        for source in range(20):
            for destination in range(20):
                result = oracle.run_copy(source, destination)
                self.assertEqual(result.configuration.destination, destination + source)
                self.assertEqual(result.configuration.source, source)

    def test_emit_history_is_unchanged(self) -> None:
        for output in (0, 1, 17, 10_000):
            result = oracle.run_copy(9, 4, output=output)
            self.assertEqual(result.configuration.output, output)

    def test_invalid_fuel_and_register_values_are_rejected(self) -> None:
        for invalid in (-1, True, 1.5):
            with self.subTest(fuel=invalid):
                with self.assertRaises(ValueError):
                    oracle.run_copy(3, 2, fuel=invalid)
        for source, destination, output in (
            (-1, 0, 0), (0, -1, 0), (0, 0, -1),
            (True, 0, 0), (0, False, 0), (0, 0, True),
        ):
            with self.subTest(source=source, destination=destination, output=output):
                with self.assertRaises(ValueError):
                    oracle.run_copy(source, destination, output=output)

    def test_transition_graph_has_unique_successors_and_halt_is_absorbing(self) -> None:
        for source in range(8):
            for destination in range(5):
                initial = oracle.Configuration(0, source, destination, 0, 3)
                first = oracle.step(initial)
                second = oracle.step(initial)
                self.assertEqual(first, second)
        halted = oracle.Configuration(5, 8, 9, 0, 11)
        self.assertIsNone(oracle.step(halted))
        result = oracle.run_fuel(halted, 0)
        self.assertEqual(result.status, oracle.Status.HALTED)
        self.assertEqual(result.configuration, halted)


if __name__ == "__main__":
    unittest.main(verbosity=2)
