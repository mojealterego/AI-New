"""Independent oracle for the Square and Cantor pairing contracts."""

from __future__ import annotations


def square_result(value: int) -> int:
    if value < 0:
        raise ValueError("value must be non-negative")
    return value * value


def square_budget(value: int) -> int:
    if value < 0:
        raise ValueError("value must be non-negative")
    return 5 * value * value + 8 * value + 3


def cantor_pair(left: int, right: int) -> int:
    if left < 0 or right < 0:
        raise ValueError("coordinates must be non-negative")
    if left < right:
        return right * right + left
    return left * left + left + right


def verify_contract(left: int, right: int) -> dict[str, int | bool]:
    if left < 0 or right < 0:
        raise ValueError("coordinates must be non-negative")
    return {
        "left": left,
        "right": right,
        "pair": cantor_pair(left, right),
        "pair_formula_matches": cantor_pair(left, right)
        == (right * right + left if left < right else left * left + left + right),
    }
