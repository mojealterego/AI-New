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


    def test_reverse_simulation_classifies_first_and_second_component_steps(self) -> None:
        checked_first = 0
        checked_second = 0
        checked_boundaries = 0
        for component in self._small_machines():
            linked = composition.LinkedMachine(
                component,
                component,
                first_result=0,
                second_input=0,
            )
            for label in range(2):
                for counter in range(3):
                    for output in (0, 7):
                        first_state = composition.LinkedConfiguration(
                            composition.Phase.FIRST,
                            label,
                            None,
                            (counter,),
                            (2,),
                            output,
                        )
                        first_next = composition.linked_step(linked, first_state)
                        instruction = component.instructions[label]
                        if isinstance(instruction, base.Halt):
                            expected_kind = (
                                composition.BoundaryKind.ZERO_EXIT
                                if counter == 0
                                else composition.BoundaryKind.TRANSFER
                            )
                            self.assertIsNotNone(first_next)
                            self.assertEqual(
                                composition.classify_first_halt_boundary(
                                    linked,
                                    first_state,
                                    first_next,
                                ),
                                expected_kind,
                            )
                            checked_boundaries += 1
                        else:
                            original = composition.reverse_first_step(
                                linked,
                                first_state,
                                first_next,
                            )
                            expected = base.step(
                                component,
                                base.Configuration(label, (counter,), output),
                            )
                            self.assertEqual(original, expected)
                            checked_first += 1

                        second_state = composition.LinkedConfiguration(
                            composition.Phase.SECOND,
                            label,
                            None,
                            (3,),
                            (counter,),
                            output,
                        )
                        second_next = composition.linked_step(linked, second_state)
                        if isinstance(instruction, base.Halt):
                            self.assertIsNone(second_next)
                        else:
                            original = composition.reverse_second_step(
                                linked,
                                second_state,
                                second_next,
                            )
                            expected = base.step(
                                component,
                                base.Configuration(label, (counter,), output),
                            )
                            self.assertEqual(original, expected)
                            checked_second += 1

        self.assertEqual(checked_first + checked_boundaries, 1_944)
        self.assertGreater(checked_first, 0)
        self.assertGreater(checked_second, 0)
        self.assertGreater(checked_boundaries, 0)

    def test_reverse_transfer_step_and_invalid_successors(self) -> None:
        first = composition.register_identity_machine()
        second = composition.register_double_machine()
        linked = composition.LinkedMachine(first, second, first_result=1, second_input=0)
        checked = 0
        for return_label in range(len(first.instructions)):
            for source_value in range(6):
                for target_value in range(4):
                    state = composition.LinkedConfiguration(
                        composition.Phase.TRANSFER,
                        label=0,
                        return_label=return_label,
                        first_counters=(0, source_value),
                        second_counters=(target_value, 0, 0),
                        output=19,
                    )
                    successor = composition.linked_step(linked, state)
                    self.assertIsNotNone(successor)
                    reversed_successor = composition.reverse_transfer_step(
                        linked,
                        state,
                        successor,
                    )
                    self.assertEqual(reversed_successor, successor)
                    checked += 1

        self.assertEqual(checked, len(first.instructions) * 6 * 4)

        transfer_state = composition.LinkedConfiguration(
            composition.Phase.TRANSFER,
            label=0,
            return_label=3,
            first_counters=(0, 2),
            second_counters=(5, 0, 0),
            output=19,
        )
        actual = composition.linked_step(linked, transfer_state)
        self.assertIsNotNone(actual)
        invalid = composition.LinkedConfiguration(
            composition.Phase.SECOND,
            label=second.start,
            return_label=None,
            first_counters=transfer_state.first_counters,
            second_counters=transfer_state.second_counters,
            output=transfer_state.output,
        )
        with self.assertRaises(ValueError):
            composition.reverse_transfer_step(linked, transfer_state, invalid)

        first_halt = composition.LinkedConfiguration(
            composition.Phase.FIRST,
            label=3,
            return_label=None,
            first_counters=(0, 2),
            second_counters=(0, 0, 0),
            output=19,
        )
        first_halt_next = composition.linked_step(linked, first_halt)
        self.assertIsNotNone(first_halt_next)
        wrong_phase = composition.LinkedConfiguration(
            composition.Phase.FIRST,
            label=3,
            return_label=None,
            first_counters=(0, 2),
            second_counters=(0, 0, 0),
            output=18,
        )
        with self.assertRaises(ValueError):
            composition.classify_first_halt_boundary(
                linked,
                first_halt,
                wrong_phase,
            )


    def test_decompose_complete_run_when_second_entry_is_active(self) -> None:
        first = composition.register_identity_machine()
        second = composition.register_double_machine()
        linked = composition.LinkedMachine(first, second, first_result=1, second_input=0)

        for value in range(17):
            initial = composition.initial_linked_configuration(linked, 0, value)
            first_fuel = 2 * value + 1
            handoff_fuel = 2 * value + 1
            second_fuel = 5 * value + 2
            at_second_start = composition.decompose_linked_execution(
                linked,
                first_fuel + handoff_fuel,
                initial,
            )
            self.assertEqual(at_second_start.status, base.RunStatus.FUEL_EXHAUSTED)
            self.assertTrue(at_second_start.entered_second)
            self.assertIsNone(at_second_start.pending_transfer)
            self.assertEqual(at_second_start.first_transitions, first_fuel)
            self.assertEqual(len(at_second_start.transfer_cycles), value)
            self.assertEqual(
                [cycle.source_value_before for cycle in at_second_start.transfer_cycles],
                list(range(value, 0, -1)),
            )
            self.assertTrue(
                all(cycle.halt_configuration.phase is composition.Phase.FIRST
                    and cycle.transfer_configuration.phase is composition.Phase.TRANSFER
                    and cycle.returned_configuration.phase is composition.Phase.FIRST
                    for cycle in at_second_start.transfer_cycles)
            )
            self.assertEqual(at_second_start.transfer_transitions, 2 * value)
            self.assertEqual(at_second_start.boundary_transitions, 1)
            self.assertEqual(at_second_start.second_transitions, 0)
            self.assertEqual(len(at_second_start.second_trace), 1)
            self.assertEqual(at_second_start.second_trace[0].label, second.start)
            self.assertEqual(at_second_start.final.phase, composition.Phase.SECOND)
            self.assertEqual(at_second_start.accounted_transitions, first_fuel + handoff_fuel)

            complete = composition.decompose_linked_execution(
                linked,
                first_fuel + handoff_fuel + second_fuel,
                initial,
            )
            unsplit = composition.run_linked_fuel(
                linked,
                first_fuel + handoff_fuel + second_fuel,
                initial,
            )
            self.assertEqual(complete.status, base.RunStatus.HALTED)
            self.assertEqual(complete.final, unsplit.configuration)
            self.assertEqual(complete.transitions, unsplit.transitions)
            self.assertEqual(complete.first_transitions, first_fuel)
            self.assertEqual(len(complete.transfer_cycles), value)
            self.assertEqual(complete.boundary_transitions, 1)
            self.assertEqual(complete.second_transitions, second_fuel)
            self.assertEqual(complete.accounted_transitions, complete.transitions)
            self.assertEqual(complete.second_trace[-1].output, 0)

    def test_decompose_partial_first_and_transfer_phases_without_losing_steps(self) -> None:
        first = composition.register_identity_machine()
        second = composition.register_double_machine()
        linked = composition.LinkedMachine(first, second, first_result=1, second_input=0)

        for value in range(1, 17):
            initial = composition.initial_linked_configuration(linked, 0, value)
            first_fuel = 2 * value + 1

            partial_first = composition.decompose_linked_execution(
                linked,
                first_fuel - 1,
                initial,
            )
            self.assertEqual(partial_first.status, base.RunStatus.FUEL_EXHAUSTED)
            self.assertFalse(partial_first.entered_second)
            self.assertEqual(partial_first.final.phase, composition.Phase.FIRST)
            self.assertIsNone(partial_first.pending_transfer)
            self.assertEqual(partial_first.first_transitions, first_fuel - 1)
            self.assertEqual(partial_first.transfer_transitions, 0)
            self.assertEqual(partial_first.second_transitions, 0)
            self.assertEqual(partial_first.accounted_transitions, first_fuel - 1)

            partial_transfer = composition.decompose_linked_execution(
                linked,
                first_fuel + 1,
                initial,
            )
            self.assertEqual(partial_transfer.status, base.RunStatus.FUEL_EXHAUSTED)
            self.assertFalse(partial_transfer.entered_second)
            self.assertEqual(partial_transfer.final.phase, composition.Phase.TRANSFER)
            self.assertIsNotNone(partial_transfer.pending_transfer)
            self.assertEqual(partial_transfer.first_transitions, first_fuel)
            self.assertEqual(len(partial_transfer.transfer_cycles), 0)
            self.assertEqual(partial_transfer.transfer_transitions, 1)
            self.assertEqual(partial_transfer.second_transitions, 0)
            self.assertEqual(partial_transfer.accounted_transitions, first_fuel + 1)
            self.assertEqual(
                partial_transfer.final.first_counters[1],
                value - 1,
            )
            self.assertEqual(
                partial_transfer.final.second_counters[0],
                0,
            )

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
