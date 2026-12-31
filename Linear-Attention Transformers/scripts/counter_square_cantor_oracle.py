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


def square_machine_run(value: int, fuel: int) -> tuple[str, int, int, int, int, int, int]:
    """Execute the concrete 5-register controller with bounded fuel.

    Returns status, label, R0, R1, R2, R3, R4.
    """
    if value < 0 or fuel < 0:
        raise ValueError("value and fuel must be non-negative")
    r0, r1, r2, r3, r4 = value, 0, 0, 0, 0
    label = 0
    for _ in range(fuel):
        if label == 12:
            return ("HALTED", label, r0, r1, r2, r3, r4)
        if label == 0:
            if r0 == 0: label = 3
            else: r0 -= 1; label = 1
        elif label == 1:
            r1 += 1; label = 2
        elif label == 2:
            r3 += 1; label = 0
        elif label == 3:
            if r3 == 0: label = 6
            else: r3 -= 1; label = 4
        elif label == 4:
            if r3 == 0: label = 3
            else: r3 -= 1; label = 5
        elif label == 5:
            r0 += 1; label = 3
        elif label == 6:
            if r1 == 0: label = 12
            else: r1 -= 1; label = 7
        elif label == 7:
            if r1 == 0: label = 12
            else: r1 -= 1; label = 8
        elif label == 8:
            if r0 == 0: label = 10
            else: r0 -= 1; label = 9
        elif label == 9:
            r2 += 1; label = 10
        elif label == 10:
            if r4 == 0: label = 6
            else: r4 -= 1; label = 11
        elif label == 11:
            r0 += 1; label = 10
        else:
            raise AssertionError(f"unknown label {label}")
    status = "HALTED" if label == 12 else "FUEL_EXHAUSTED"
    return (status, label, r0, r1, r2, r3, r4)
