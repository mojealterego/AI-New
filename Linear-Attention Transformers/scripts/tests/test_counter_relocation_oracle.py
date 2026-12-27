from __future__ import annotations

import unittest

from scripts import counter_machine_oracle as base
from scripts import counter_relocation_oracle as relocation


class CounterRelocationOracleTests(unittest.TestCase):
    @staticmethod
    def _small_machines():
        instructions = (
            base.Increment(0, 0),
            base.Increment(0, 1),
            *(
                base.ZeroOrDecrement(0, zero, positive)
                for zero in range(2)
                for positive in range(2)
            ),
            base.Emit(0),
            base.Emit(1),
            base.Halt(),
        )
        for start in range(2):
            for first in instructions:
                for second in instructions:
                    yield base.Machine(1, start, (first, second))

    def test_reserved_label_and_counter_are_outside_the_lifted_machine(self) -> None:
        for machine in self._small_machines():
            lifted = relocation.lift_machine(machine)
            self.assertEqual(lifted.instructions[0], base.Halt())
            self.assertEqual(lifted.start, machine.start + 1)
            self.assertEqual(lifted.counter_count, machine.counter_count + 1)
            for configuration in (
                base.Configuration(0, (0,), 0),
                base.Configuration(1, (2,), 7),
            ):
                lifted_configuration = relocation.lift_configuration(configuration)
                self.assertEqual(lifted_configuration.label, configuration.label + 1)
                self.assertEqual(lifted_configuration.counters[0], 0)
                self.assertEqual(lifted_configuration.counters[1:], configuration.counters)
                self.assertEqual(lifted_configuration.output, configuration.output)

    def test_single_step_commutes_for_all_two_label_small_machines(self) -> None:
        checked = 0
        for machine in self._small_machines():
            for label in range(2):
                for counter in range(3):
                    for output in (0, 7):
                        state = base.Configuration(label, (counter,), output)
                        self.assertTrue(
                            relocation.step_commutes(machine, state),
                            msg=(machine, state),
                        )
                        checked += 1
        self.assertEqual(checked, 1_944)

    def test_bounded_execution_commutes_for_all_small_machine_runs(self) -> None:
        checked = 0
        for machine in self._small_machines():
            for label in range(2):
                for counter in range(3):
                    for output in (0, 7):
                        state = base.Configuration(label, (counter,), output)
                        for fuel in range(6):
                            self.assertTrue(
                                relocation.run_fuel_commutes(machine, fuel, state),
                                msg=(machine, state, fuel),
                            )
                            checked += 1
        self.assertEqual(checked, 11_664)


if __name__ == "__main__":
    unittest.main(verbosity=2)
