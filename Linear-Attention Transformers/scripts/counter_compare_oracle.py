#!/usr/bin/env python3
"""Independent reference machine for source-preserving Nat comparison."""
from __future__ import annotations

from dataclasses import dataclass
from enum import Enum


class Status(str, Enum):
    HALTED = "HALTED"
    FUEL_EXHAUSTED = "FUEL_EXHAUSTED"


@dataclass(frozen=True, slots=True)
class Configuration:
    label: int
    left: int
    right: int
    scratch_left: int
    scratch_right: int
    result: int
    output: int
    zero_sentinel: int = 0


@dataclass(frozen=True, slots=True)
class Result:
    status: Status
    configuration: Configuration
    transitions: int


def _natural(value: object) -> bool:
    return type(value) is int and value >= 0


def validate(configuration: Configuration) -> None:
    if not isinstance(configuration, Configuration):
        raise ValueError("configuration must be a Configuration")
    if type(configuration.label) is not int or not 0 <= configuration.label <= 14:
        raise ValueError("label must be in the range 0..14")
    registers = (
        configuration.left,
        configuration.right,
        configuration.scratch_left,
        configuration.scratch_right,
        configuration.result,
        configuration.output,
        configuration.zero_sentinel,
    )
    if not all(_natural(value) for value in registers):
        raise ValueError("registers and output must be natural numbers")
    if configuration.zero_sentinel != 0:
        raise ValueError("the controller sentinel register must remain zero")


def result_code(left: int, right: int) -> int:
    if not _natural(left) or not _natural(right):
        raise ValueError("comparison operands must be natural numbers")
    return 0 if left < right else 2 if right < left else 1


def comparison_fuel(
    left: int, right: int, scratch_left: int = 0, scratch_right: int = 0
) -> int:
    values = (left, right, scratch_left, scratch_right)
    if not all(_natural(value) for value in values):
        raise ValueError("operands and scratch registers must be natural numbers")
    overhead = 2 * scratch_left + 2 * scratch_right
    if left < right:
        return 8 * left + 8 + overhead
    if right < left:
        return 8 * right + 9 + overhead
    return 8 * left + 5 + overhead


def step(configuration: Configuration) -> Configuration | None:
    """One deterministic controller transition; None denotes halt label 14."""
    validate(configuration)
    label = configuration.label
    left = configuration.left
    right = configuration.right
    scratch_left = configuration.scratch_left
    scratch_right = configuration.scratch_right
    result = configuration.result
    output = configuration.output
    zero = configuration.zero_sentinel

    def state(
        next_label: int,
        *,
        next_left: int = left,
        next_right: int = right,
        next_scratch_left: int = scratch_left,
        next_scratch_right: int = scratch_right,
        next_result: int = result,
    ) -> Configuration:
        return Configuration(
            next_label,
            next_left,
            next_right,
            next_scratch_left,
            next_scratch_right,
            next_result,
            output,
            zero,
        )

    if label == 0:
        return state(4) if left == 0 else state(1, next_left=left - 1)
    if label == 1:
        return state(2, next_scratch_left=scratch_left + 1)
    if label == 2:
        return state(8) if right == 0 else state(3, next_right=right - 1)
    if label == 3:
        return state(0, next_scratch_right=scratch_right + 1)
    if label == 4:
        return state(6) if right == 0 else state(5, next_right=right - 1)
    if label == 5:
        return state(7, next_scratch_right=scratch_right + 1)
    if label == 6:
        return state(10, next_result=result + 1)
    if label == 7:
        return state(10) if zero == 0 else None
    if label == 8:
        return state(9, next_result=result + 1)
    if label == 9:
        return state(10, next_result=result + 1)
    if label == 10:
        return (
            state(12, next_scratch_right=0)
            if scratch_right == 0
            else state(11, next_scratch_right=scratch_right - 1)
        )
    if label == 11:
        return state(10, next_right=right + 1)
    if label == 12:
        return (
            state(14, next_scratch_left=0)
            if scratch_left == 0
            else state(13, next_scratch_left=scratch_left - 1)
        )
    if label == 13:
        return state(12, next_left=left + 1)
    return None


def run_fuel(initial: Configuration, fuel: int) -> Result:
    if not _natural(fuel):
        raise ValueError("fuel must be a non-negative integer")
    validate(initial)
    current = initial
    transitions = 0
    while transitions < fuel:
        successor = step(current)
        if successor is None:
            return Result(Status.HALTED, current, transitions)
        current = successor
        transitions += 1
    if current.label == 14:
        return Result(Status.HALTED, current, transitions)
    return Result(Status.FUEL_EXHAUSTED, current, transitions)


def run_compare(
    left: int,
    right: int,
    *,
    scratch_left: int = 0,
    scratch_right: int = 0,
    output: int = 0,
    fuel: int | None = None,
) -> Result:
    budget = (
        comparison_fuel(left, right, scratch_left, scratch_right)
        if fuel is None
        else fuel
    )
    initial = Configuration(
        0, left, right, scratch_left, scratch_right, 0, output, 0
    )
    return run_fuel(initial, budget)
