import unittest

from counter_square_cantor_oracle import (
    cantor_pair,
    square_budget,
    square_result,
    verify_contract,
    square_machine_run,
)


class SquareCantorOracleTests(unittest.TestCase):
    def test_square_grid(self) -> None:
        for value in range(41):
            self.assertEqual(square_result(value), value * value)

    def test_square_budget(self) -> None:
        for value in range(41):
            self.assertEqual(square_budget(value), 5 * value * value + 8 * value + 3)

    def test_square_boundaries(self) -> None:
        self.assertEqual(square_result(0), 0)
        self.assertEqual(square_result(1), 1)
        self.assertEqual(square_budget(0), 3)
        self.assertEqual(square_budget(1), 16)

    def test_cantor_grid(self) -> None:
        for left in range(41):
            for right in range(41):
                expected = right * right + left if left < right else left * left + left + right
                self.assertEqual(cantor_pair(left, right), expected)

    def test_cantor_branch_boundaries(self) -> None:
        self.assertEqual(cantor_pair(2, 5), 27)
        self.assertEqual(cantor_pair(5, 2), 32)
        self.assertEqual(cantor_pair(4, 4), 24)

    def test_contract_report(self) -> None:
        report = verify_contract(7, 9)
        self.assertEqual(report["pair"], 88)
        self.assertTrue(report["pair_formula_matches"])

    def test_reject_negative_inputs(self) -> None:
        for fn, args in (
            (square_result, (-1,)),
            (square_budget, (-1,)),
            (cantor_pair, (-1, 0)),
            (cantor_pair, (0, -1)),
        ):
            with self.assertRaises(ValueError):
                fn(*args)

    def test_square_machine_exact_and_one_short(self) -> None:
        for value in range(13):
            exact = square_machine_run(value, square_budget(value))
            self.assertEqual(exact, ("HALTED", 12, value, 0, value * value, 0, 0))
            short = square_machine_run(value, square_budget(value) - 1)
            self.assertEqual(short[0], "FUEL_EXHAUSTED")
            self.assertNotEqual(short[1], 12)

    def test_determinism(self) -> None:
        cases = [(0, 0), (1, 7), (7, 1), (12, 12), (40, 3)]
        for left, right in cases:
            self.assertEqual(cantor_pair(left, right), cantor_pair(left, right))


if __name__ == "__main__":
    unittest.main()
