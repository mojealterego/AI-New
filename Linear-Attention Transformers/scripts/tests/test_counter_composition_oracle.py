from __future__ import annotations

import unittest

from scripts import counter_composition_oracle as composition
from scripts import counter_machine_oracle as base


class CounterCompositionOracleTests(unittest.TestCase):
    def test_fragment_namespaces_and_labels_remain_disjoint(self) -> None:
        first = composition.register_identity_machine()
        second = composition.register_double_machine()
        linked = composition.LinkedMachine(first, second, first_result=1, second_input=0)
        state = composition.initial_linked_configuration(linked, first_input=0, first_value=9)

        self.assertEqual(state.phase, composition.Phase.FIRST)
        self.assertEqual(state.label, first.start)
        self.assertEqual(state.first_counters, (9, 0))
        self.assertEqual(state.second_counters, (0, 0, 0))
        self.assertNotEqual(
            (composition.Phase.FIRST, 0),
            (composition.Phase.SECOND, 0),
        )

    def test_transfer_loop_moves_all_values_without_changing_output(self) -> None:
        first = composition.register_identity_machine()
        second = composition.register_double_machine()
        linked = composition.LinkedMachine(first, second, first_result=1, second_input=0)

        for source_value in range(13):
            for existing_target in range(5):
                start = composition.LinkedConfiguration(
                    composition.Phase.FIRST,
                    label=3,
                    return_label=None,
                    first_counters=(0, source_value),
                    second_counters=(existing_target, 0, 0),
                    output=7,
                )
                result = composition.run_linked_fuel(
                    linked,
                    2 * source_value + 1,
                    start,
                )
                self.assertEqual(result.status, base.RunStatus.FUEL_EXHAUSTED)
                self.assertEqual(result.transitions, 2 * source_value + 1)
                self.assertEqual(result.configuration.phase, composition.Phase.SECOND)
                self.assertEqual(result.configuration.label, second.start)
                self.assertEqual(result.configuration.first_counters[1], 0)
                self.assertEqual(
                    result.configuration.second_counters[0],
                    existing_target + source_value,
                )
                self.assertEqual(result.configuration.output, 7)

    def test_composed_register_identity_then_double(self) -> None:
        first = composition.register_identity_machine()
        second = composition.register_double_machine()
        linked = composition.LinkedMachine(first, second, first_result=1, second_input=0)

        for value in range(257):
            initial = composition.initial_linked_configuration(
                linked,
                first_input=0,
                first_value=value,
            )
            exact_fuel = 9 * value + 4
            first_fuel = 2 * value + 1
            first_stage = composition.run_linked_fuel(
                linked,
                first_fuel,
                initial,
            )
            self.assertEqual(first_stage.status, base.RunStatus.FUEL_EXHAUSTED)
            self.assertEqual(first_stage.transitions, first_fuel)
            self.assertEqual(first_stage.configuration.phase, composition.Phase.FIRST)
            self.assertEqual(first_stage.configuration.label, 3)
            self.assertEqual(first_stage.configuration.first_counters[1], value)
            self.assertEqual(first_stage.configuration.second_counters, (0, 0, 0))
            self.assertEqual(first_stage.configuration.output, 0)

            remaining_fuel = exact_fuel - first_fuel
            result = composition.run_linked_fuel(linked, exact_fuel, initial)
            suffix = composition.run_linked_fuel(
                linked,
                remaining_fuel,
                first_stage.configuration,
            )
            self.assertEqual(result.status, base.RunStatus.HALTED)
            self.assertEqual(result.transitions, exact_fuel)
            self.assertEqual(result.configuration.phase, composition.Phase.SECOND)
            self.assertEqual(result.configuration.second_counters[1], 2 * value)
            self.assertEqual(result.configuration.first_counters[1], 0)
            self.assertEqual(result.configuration.second_counters[0], 0)
            self.assertEqual(result.configuration.output, 0)
            self.assertEqual(suffix.status, result.status)
            self.assertEqual(suffix.transitions, remaining_fuel)
            self.assertEqual(suffix.configuration, result.configuration)

            short = composition.run_linked_fuel(
                linked,
                exact_fuel - 1,
                composition.initial_linked_configuration(
                    linked,
                    first_input=0,
                    first_value=value,
                ),
            )
            self.assertEqual(short.status, base.RunStatus.FUEL_EXHAUSTED)
            self.assertEqual(short.transitions, exact_fuel - 1)


    def test_emit_effects_accumulate_across_both_fragments(self) -> None:
        first = base.Machine(
            counter_count=1,
            start=0,
            instructions=(base.Emit(1), base.Halt()),
        )
        second = base.Machine(
            counter_count=1,
            start=0,
            instructions=(base.Emit(1), base.Halt()),
        )
        linked = composition.LinkedMachine(
            first,
            second,
            first_result=0,
            second_input=0,
        )
        initial = composition.initial_linked_configuration(
            linked,
            first_input=0,
            first_value=0,
        )
        result = composition.run_linked_fuel(linked, 3, initial)
        self.assertEqual(result.status, base.RunStatus.HALTED)
        self.assertEqual(result.transitions, 3)
        self.assertEqual(result.configuration.output, 2)


    def test_transfer_loop_uses_exactly_two_n_plus_one_transitions(self) -> None:
        first = composition.register_identity_machine()
        second = composition.register_double_machine()
        linked = composition.LinkedMachine(first, second, first_result=1, second_input=0)

        for source_value in range(257):
            for existing_target in (0, 3, 11):
                initial = composition.LinkedConfiguration(
                    composition.Phase.FIRST,
                    label=3,
                    return_label=None,
                    first_counters=(0, source_value),
                    second_counters=(existing_target, 0, 0),
                    output=19,
                )
                exact_budget = 2 * source_value + 1
                exact = composition.run_linked_fuel(linked, exact_budget, initial)
                self.assertEqual(exact.transitions, exact_budget)
                self.assertEqual(exact.status, base.RunStatus.FUEL_EXHAUSTED)
                self.assertEqual(exact.configuration.phase, composition.Phase.SECOND)
                self.assertEqual(exact.configuration.label, second.start)
                self.assertEqual(exact.configuration.first_counters[1], 0)
                self.assertEqual(
                    exact.configuration.second_counters[0],
                    existing_target + source_value,
                )
                self.assertEqual(exact.configuration.output, 19)

                short = composition.run_linked_fuel(
                    linked,
                    2 * source_value,
                    initial,
                )
                self.assertEqual(short.status, base.RunStatus.FUEL_EXHAUSTED)
                self.assertEqual(short.transitions, 2 * source_value)
                self.assertEqual(short.configuration.phase, composition.Phase.FIRST)
                self.assertEqual(short.configuration.label, 3)
                self.assertEqual(short.configuration.first_counters[1], 0)
                self.assertEqual(
                    short.configuration.second_counters[0],
                    existing_target + source_value,
                )
                self.assertEqual(short.configuration.output, 19)

    def test_invalid_fuel_and_register_interface_are_rejected(self) -> None:
        first = composition.register_identity_machine()
        second = composition.register_double_machine()
        for result_register in (-1, 2, True):
            with self.subTest(result_register=result_register):
                with self.assertRaises(ValueError):
                    composition.LinkedMachine(first, second, result_register, 0)
        for input_register in (-1, 3, True):
            with self.subTest(input_register=input_register):
                with self.assertRaises(ValueError):
                    composition.LinkedMachine(first, second, 1, input_register)

        linked = composition.LinkedMachine(first, second, 1, 0)
        initial = composition.initial_linked_configuration(linked, 0, 3)
        for fuel in (-1, True, 1.5):
            with self.subTest(fuel=fuel):
                with self.assertRaises(ValueError):
                    composition.run_linked_fuel(linked, fuel, initial)


if __name__ == "__main__":
    unittest.main(verbosity=2)
