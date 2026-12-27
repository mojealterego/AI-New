from __future__ import annotations

import unittest

from scripts import counter_machine_oracle as oracle


class CounterMachineSemanticOracleTests(unittest.TestCase):
    def test_generated_tokens_reproduce_all_two_label_small_machine_steps(self) -> None:
        instructions = (
            oracle.Increment(0, 0),
            oracle.Increment(0, 1),
            *(
                oracle.ZeroOrDecrement(0, zero, positive)
                for zero in range(2)
                for positive in range(2)
            ),
            oracle.Emit(0),
            oracle.Emit(1),
            oracle.Halt(),
        )
        checked = 0
        for start in range(2):
            for first in instructions:
                for second in instructions:
                    machine = oracle.Machine(1, start, (first, second))
                    for label in range(2):
                        for counter in range(3):
                            state = oracle.Configuration(label, (counter,), 11)
                            token = oracle.next_token(machine, state)
                            direct = oracle.step(machine, state)
                            if token is None:
                                self.assertIsNone(direct)
                                self.assertIsInstance(machine.instructions[label], oracle.Halt)
                            else:
                                self.assertTrue(oracle.token_operation_is_legal(state, token))
                                self.assertEqual(
                                    oracle.apply_token(machine, 0, state, token),
                                    direct,
                                )
                                self.assertEqual(
                                    oracle.token_is_stop(machine, token),
                                    isinstance(machine.instructions[token[1]], oracle.Halt),
                                )
                            checked += 1
        self.assertEqual(checked, 972)

    def test_bos_input_and_saturating_operation_match_token_contract(self) -> None:
        machine = oracle.identity_machine()
        state = oracle.Configuration(4, (2, 3), 9)
        self.assertEqual(
            oracle.apply_token(machine, 0, state, ("bos",)),
            oracle.Configuration(machine.start, (2, 3), 9),
        )
        self.assertEqual(
            oracle.apply_token(machine, 0, state, ("input",)),
            oracle.Configuration(machine.start, (3, 3), 9),
        )
        saturated = oracle.apply_token(
            machine, 0, oracle.Configuration(0, (0, 0), 0),
            ("step", 1, ("decrement", 0)),
        )
        self.assertEqual(saturated.counters, (0, 0))
        self.assertFalse(
            oracle.token_operation_is_legal(
                oracle.Configuration(0, (0, 0), 0),
                ("step", 1, ("decrement", 0)),
            )
        )
        for malformed_operation in (
            ("decrement",),
            ("increment", True),
            ("unknown",),
            ("noop", 0),
            ("emit", 0),
        ):
            self.assertFalse(
                oracle.token_operation_is_legal(
                    oracle.Configuration(0, (1, 0), 0),
                    ("step", 1, malformed_operation),
                )
            )
        self.assertTrue(oracle.token_is_stop(machine, ("step", 5, ("noop",))))

    def test_invalid_tokens_are_rejected_before_state_mutation(self) -> None:
        machine = oracle.identity_machine()
        state = oracle.Configuration(0, (1, 0), 0)
        invalid_tokens = (
            (),
            ("step", 99, ("noop",)),
            ("step", 1, ("increment", 99)),
            ("step", 1, ("increment", True)),
            ("step", 1, ("unknown",)),
            ("step", 1, ("emit", 0)),
            ["bos"],
        )
        for token in invalid_tokens:
            with self.subTest(token=token):
                with self.assertRaises(ValueError):
                    oracle.apply_token(machine, 0, state, token)
        with self.assertRaises(ValueError):
            oracle.apply_token(machine, True, state, ("input",))

    def test_instruction_semantics_increment_zero_decrement_emit_and_halt(self) -> None:
        machine = oracle.Machine(
            counter_count=2,
            start=0,
            instructions=(
                oracle.Increment(1, 1),
                oracle.ZeroOrDecrement(0, 2, 3),
                oracle.Emit(4),
                oracle.Halt(),
                oracle.Halt(),
            ),
        )
        initial = oracle.Configuration(0, (0, 4), 7)
        incremented = oracle.step(machine, initial)
        self.assertEqual(incremented, oracle.Configuration(1, (0, 5), 7))
        zero_branch = oracle.step(machine, incremented)
        self.assertEqual(zero_branch, oracle.Configuration(2, (0, 5), 7))
        emitted = oracle.step(machine, zero_branch)
        self.assertEqual(emitted, oracle.Configuration(4, (0, 5), 8))
        self.assertIsNone(oracle.step(machine, oracle.Configuration(3, (0, 0), 0)))

        positive_machine = oracle.Machine(
            1, 0, (oracle.ZeroOrDecrement(0, 1, 2), oracle.Halt(), oracle.Halt())
        )
        positive = oracle.step(positive_machine, oracle.Configuration(0, (3,), 0))
        self.assertEqual(positive, oracle.Configuration(2, (2,), 0))

    def test_fuel_zero_distinguishes_halt_from_nonhalt(self) -> None:
        machine = oracle.identity_machine()
        halted = oracle.Configuration(5, (0, 0), 3)
        active = oracle.Configuration(0, (1, 0), 0)
        self.assertEqual(
            oracle.run_fuel(machine, 0, halted).status,
            oracle.RunStatus.HALTED,
        )
        exhausted = oracle.run_fuel(machine, 0, active)
        self.assertEqual(exhausted.status, oracle.RunStatus.FUEL_EXHAUSTED)
        self.assertEqual(exhausted.configuration, active)
        self.assertEqual(exhausted.transitions, 0)

    def test_exact_fuel_budget_recognizes_halt_at_zero_remaining_fuel(self) -> None:
        complete = oracle.run_identity(7, fuel=30)
        one_short = oracle.run_identity(7, fuel=29)
        self.assertEqual(complete.status, oracle.RunStatus.HALTED)
        self.assertEqual(complete.transitions, 30)
        self.assertEqual(complete.configuration.output, 7)
        self.assertEqual(one_short.status, oracle.RunStatus.FUEL_EXHAUSTED)
        self.assertEqual(one_short.transitions, 29)

    def test_identity_machine_for_inputs_zero_through_sixteen(self) -> None:
        for value in range(17):
            with self.subTest(value=value):
                result = oracle.run_identity(value)
                self.assertEqual(result.status, oracle.RunStatus.HALTED)
                self.assertEqual(result.configuration.output, value)
                self.assertEqual(result.configuration.counters, (0, 0))
                self.assertEqual(result.transitions, 4 * value + 2)

    def test_double_machine_for_inputs_zero_through_sixteen(self) -> None:
        for value in range(17):
            with self.subTest(value=value):
                result = oracle.run_double(value)
                self.assertEqual(result.status, oracle.RunStatus.HALTED)
                self.assertEqual(result.configuration.output, 2 * value)
                self.assertEqual(result.configuration.counters, (0, 0))
                self.assertEqual(result.transitions, 5 * value + 2)

    def test_addition_machine_for_all_pairs_zero_through_eight(self) -> None:
        for left in range(9):
            for right in range(9):
                with self.subTest(left=left, right=right):
                    result = oracle.run_addition(left, right)
                    self.assertEqual(result.status, oracle.RunStatus.HALTED)
                    self.assertEqual(result.configuration.output, left + right)
                    self.assertEqual(result.configuration.counters, (0, 0, 0))
                    self.assertEqual(result.transitions, 4 * left + 4 * right + 3)

    def test_machine_and_configuration_validation_reject_invalid_values(self) -> None:
        invalid_machines = (
            (0, 0, (oracle.Halt(),)),
            (1, True, (oracle.Halt(),)),
            (1, 0, (oracle.Increment(True, 0),)),
            (1, 0, (oracle.ZeroOrDecrement(0, 1, 4),)),
            (1, 0, (object(),)),
            (1, 0, (oracle.Emit(-1),)),
        )
        for counter_count, start, instructions in invalid_machines:
            with self.subTest(counter_count=counter_count, start=start, instructions=instructions):
                with self.assertRaises(ValueError):
                    oracle.Machine(counter_count, start, instructions)

        machine = oracle.identity_machine()
        invalid_configs = (
            oracle.Configuration(6, (0, 0), 0),
            oracle.Configuration(0, (0,), 0),
            oracle.Configuration(0, (0, -1), 0),
            oracle.Configuration(0, (0, True), 0),
            oracle.Configuration(0, (0, 0), -1),
        )
        for config in invalid_configs:
            with self.subTest(config=config):
                with self.assertRaises(ValueError):
                    oracle.step(machine, config)

    def test_invalid_fuel_and_input_encodings_are_rejected(self) -> None:
        machine = oracle.identity_machine()
        config = oracle.initial_configuration(machine, 0, 4)
        for fuel in (-1, True, 1.5):
            with self.subTest(fuel=fuel):
                with self.assertRaises(ValueError):
                    oracle.run_fuel(machine, fuel, config)
        for counter, value in ((-1, 1), (2, 1), (0, -1), (0, True)):
            with self.subTest(counter=counter, value=value):
                with self.assertRaises(ValueError):
                    oracle.initial_configuration(machine, counter, value)


    def test_halted_runs_remain_stable_when_fuel_increases(self) -> None:
        for value in range(13):
            programs = (
                (oracle.run_identity, 4 * value + 2, value),
                (oracle.run_double, 5 * value + 2, 2 * value),
            )
            for runner, exact_fuel, expected_output in programs:
                with self.subTest(value=value, runner=runner.__name__):
                    exact = runner(value, fuel=exact_fuel)
                    self.assertEqual(exact.status, oracle.RunStatus.HALTED)
                    self.assertEqual(exact.configuration.output, expected_output)
                    for extra_fuel in (1, 2, 9):
                        extended = runner(value, fuel=exact_fuel + extra_fuel)
                        self.assertEqual(extended.status, oracle.RunStatus.HALTED)
                        self.assertEqual(extended.configuration, exact.configuration)
                        self.assertEqual(extended.transitions, exact.transitions)
                    short = runner(value, fuel=exact_fuel - 1)
                    self.assertEqual(short.status, oracle.RunStatus.FUEL_EXHAUSTED)
                    self.assertEqual(short.transitions, exact_fuel - 1)

        for left in range(9):
            for right in range(9):
                exact_fuel = 4 * left + 4 * right + 3
                exact = oracle.run_addition(left, right, fuel=exact_fuel)
                self.assertEqual(exact.status, oracle.RunStatus.HALTED)
                self.assertEqual(exact.configuration.output, left + right)
                for extra_fuel in (1, 2, 9):
                    extended = oracle.run_addition(
                        left, right, fuel=exact_fuel + extra_fuel
                    )
                    self.assertEqual(extended.status, oracle.RunStatus.HALTED)
                    self.assertEqual(extended.configuration, exact.configuration)
                    self.assertEqual(extended.transitions, exact.transitions)
                short = oracle.run_addition(left, right, fuel=exact_fuel - 1)
                self.assertEqual(short.status, oracle.RunStatus.FUEL_EXHAUSTED)
                self.assertEqual(short.transitions, exact_fuel - 1)


    def test_terminal_status_matches_the_final_instruction_exhaustively(self) -> None:
        instructions = (
            oracle.Increment(0, 0),
            oracle.Increment(0, 1),
            *(
                oracle.ZeroOrDecrement(0, zero, positive)
                for zero in range(2)
                for positive in range(2)
            ),
            oracle.Emit(0),
            oracle.Emit(1),
            oracle.Halt(),
        )
        machine_count = 0
        configuration_count = 0
        run_count = 0
        for start in range(2):
            for first in instructions:
                for second in instructions:
                    machine = oracle.Machine(1, start, (first, second))
                    machine_count += 1
                    for label in range(2):
                        for counter in range(3):
                            for output in (0, 7):
                                state = oracle.Configuration(label, (counter,), output)
                                configuration_count += 1
                                for fuel in range(6):
                                    result = oracle.run_fuel(machine, fuel, state)
                                    current_instruction = machine.instructions[
                                        result.configuration.label
                                    ]
                                    points_at_halt = isinstance(
                                        current_instruction, oracle.Halt
                                    )
                                    if result.status is oracle.RunStatus.HALTED:
                                        self.assertTrue(points_at_halt)
                                        self.assertLessEqual(result.transitions, fuel)
                                    else:
                                        self.assertFalse(points_at_halt)
                                        self.assertEqual(result.transitions, fuel)
                                    run_count += 1

        self.assertEqual(machine_count, 162)
        self.assertEqual(configuration_count, 1_944)
        self.assertEqual(run_count, 11_664)


    def test_bounded_runs_match_explicit_finite_transition_traces(self) -> None:
        def explicit_trace(machine, initial, fuel):
            current = initial
            transitions = 0
            while transitions < fuel:
                successor = oracle.step(machine, current)
                if successor is None:
                    break
                current = successor
                transitions += 1
            status = (
                oracle.RunStatus.HALTED
                if oracle.step(machine, current) is None
                else oracle.RunStatus.FUEL_EXHAUSTED
            )
            return oracle.RunResult(status, current, transitions)

        instructions = (
            oracle.Increment(0, 0),
            oracle.Increment(0, 1),
            *(
                oracle.ZeroOrDecrement(0, zero, positive)
                for zero in range(2)
                for positive in range(2)
            ),
            oracle.Emit(0),
            oracle.Emit(1),
            oracle.Halt(),
        )
        checked = 0
        for start in range(2):
            for first in instructions:
                for second in instructions:
                    machine = oracle.Machine(1, start, (first, second))
                    for label in range(2):
                        for counter in range(3):
                            for output in (0, 7):
                                initial = oracle.Configuration(label, (counter,), output)
                                for fuel in range(6):
                                    actual = oracle.run_fuel(machine, fuel, initial)
                                    reference = explicit_trace(machine, initial, fuel)
                                    self.assertEqual(actual, reference)
                                    checked += 1
        self.assertEqual(checked, 11_664)


if __name__ == "__main__":
    unittest.main(verbosity=2)
