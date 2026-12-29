#!/usr/bin/env python3
"""Independent reference machine for simultaneous min/max register evaluation."""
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
    minimum: int
    maximum: int
    output: int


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
    if type(configuration.label) is not int or not 0 <= configuration.label <= 8:
        raise ValueError("label must be in the range 0..8")
    values = (
        configuration.left, configuration.right,
        configuration.minimum, configuration.maximum, configuration.output,
    )
    if not all(_natural(value) for value in values):
        raise ValueError("registers and output must be natural numbers")


def exact_fuel(left: int, right: int) -> int:
    if not _natural(left) or not _natural(right):
        raise ValueError("operands must be natural numbers")
    return 2 * (left + right) + 2


def step(configuration: Configuration) -> Configuration | None:
    """One deterministic transition of the 9-label min/max controller."""
    validate(configuration)
    s = configuration
    if s.label == 0:
        if s.left == 0:
            return Configuration(4, 0, s.right, s.minimum, s.maximum, s.output)
        return Configuration(1, s.left - 1, s.right, s.minimum, s.maximum, s.output)
    if s.label == 1:
        if s.right == 0:
            return Configuration(6, s.left, 0, s.minimum, s.maximum, s.output)
        return Configuration(2, s.left, s.right - 1, s.minimum, s.maximum, s.output)
    if s.label == 2:
        return Configuration(3, s.left, s.right, s.minimum + 1, s.maximum, s.output)
    if s.label == 3:
        return Configuration(0, s.left, s.right, s.minimum, s.maximum + 1, s.output)
    if s.label == 4:
        if s.right == 0:
            return Configuration(8, 0, 0, s.minimum, s.maximum, s.output)
        return Configuration(5, 0, s.right - 1, s.minimum, s.maximum, s.output)
    if s.label == 5:
        return Configuration(4, 0, s.right, s.minimum, s.maximum + 1, s.output)
    if s.label == 6:
        return Configuration(7, s.left, 0, s.minimum, s.maximum + 1, s.output)
    if s.label == 7:
        if s.left == 0:
            return Configuration(8, 0, 0, s.minimum, s.maximum, s.output)
        return Configuration(6, s.left - 1, 0, s.minimum, s.maximum, s.output)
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
    if current.label == 8:
        return Result(Status.HALTED, current, transitions)
    return Result(Status.FUEL_EXHAUSTED, current, transitions)


def run_min_max(
    left: int,
    right: int,
    *,
    minimum: int = 0,
    maximum: int = 0,
    output: int = 0,
    fuel: int | None = None,
) -> Result:
    values = (left, right, minimum, maximum, output)
    if not all(_natural(value) for value in values):
        raise ValueError("operands, accumulators and output must be natural numbers")
    budget = exact_fuel(left, right) if fuel is None else fuel
    return run_fuel(Configuration(0, left, right, minimum, maximum, output), budget)
