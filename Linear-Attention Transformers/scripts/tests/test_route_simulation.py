from __future__ import annotations

import unittest
from fractions import Fraction

from scripts import route_simulation as sim


class CounterRouteIndependentSimulationTests(unittest.TestCase):
    def test_exhaustive_small_machine_semantics_and_route_scores(self) -> None:
        result = sim.exhaustive_check()
        self.assertEqual(result["machines"], 450)
        self.assertEqual(result["configurations"], 3600)
        self.assertEqual(result["route_b_score_states"], 13440)
        self.assertEqual(result["candidate_scores_checked"], 188160)

    def test_route_b_decision_value_has_counter_sign_and_uniform_bound(self) -> None:
        cases = 0
        for decrements in range(129):
            for counter in range(129):
                increments = counter + decrements
                value = sim.decision_value(increments, decrements)
                self.assertLessEqual(abs(value), 2)
                if counter == 0:
                    self.assertLess(value, 0)
                else:
                    self.assertGreater(value, 0)
                cases += 1
        self.assertEqual(cases, 129 * 129)

    def test_delta_rule_one_hot_recurrence_preserves_both_heads(self) -> None:
        self.assertEqual(sim.verify_delta_memory(128), 129)

    def test_prompt_tokens_reset_to_machine_start_and_apply_unary_input(self) -> None:
        machine = sim.Machine(1, (("halt",), ("halt",)))
        state = (0, (5, 2), 7)
        state = sim.apply_token(machine, 0, state, ("bos",))
        self.assertEqual(state, (1, (5, 2), 7))
        for _ in range(5):
            state = sim.apply_token(machine, 0, state, ("input",))
        self.assertEqual(state, (1, (10, 2), 7))

    def test_emit_token_and_machine_step_increment_output_exactly_once(self) -> None:
        machine = sim.Machine(0, (("emit", 1), ("halt",)))
        state = (0, (4, 2), 9)
        token = sim.next_token(machine, state)
        self.assertEqual(token, ("step", 1, ("emit",)))
        self.assertEqual(sim.machine_step(machine, state), (1, (4, 2), 10))
        self.assertEqual(
            sim.apply_token(machine, 0, state, token),
            (1, (4, 2), 10),
        )

    def test_illegal_decrement_and_invalid_machine_inputs_are_rejected(self) -> None:
        with self.assertRaises(ValueError):
            sim.apply_operation(("dec", 0), (0,))
        with self.assertRaises(ValueError):
            sim.Machine(2, (("halt",),))
        with self.assertRaises(ValueError):
            sim.exhaustive_check(counter_count=0)
        with self.assertRaises(ValueError):
            sim.instruction_space(True, 2)
        with self.assertRaises(ValueError):
            sim.token_space(2, 1.5)
        with self.assertRaises(ValueError):
            sim.decision_value(True, 0)
        self.assertEqual(sim.decision_value(129, 128), Fraction(1, 2**130))


    def test_malformed_instruction_shapes_raise_value_error(self) -> None:
        malformed_tables = (
            (("inc",),),
            (("test", 0),),
            (("emit", 1, 0), ("halt",)),
            (("inc", True, 0),),
            (("test", 0, 0, False),),
            ((["halt"],),),
        )
        for instructions in malformed_tables:
            with self.subTest(instructions=instructions):
                with self.assertRaises(ValueError):
                    sim.Machine(0, instructions)

    def test_invalid_configurations_and_operation_encodings_raise_value_error(self) -> None:
        machine = sim.Machine(0, (("inc", 1, 1), ("halt",)))
        invalid_configs = (
            (2, (0, 0), 0),
            (0, (0,), 0),
            (0, (0, 0), -1),
            (0, (0, -1), 0),
            (0, (0, True), 0),
            [0, (0, 0), 0],
        )
        for config in invalid_configs:
            with self.subTest(config=config):
                with self.assertRaises(ValueError):
                    sim.machine_step(machine, config)

        for operation in ((), ("noop", 0), ("emit", 0), ([], 0), ("inc",)):
            with self.subTest(operation=operation):
                with self.assertRaises(ValueError):
                    sim.apply_operation(operation, (0, 0))


if __name__ == "__main__":
    unittest.main(verbosity=2)
