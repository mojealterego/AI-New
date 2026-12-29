#!/usr/bin/env python3
"""Independent reference machine for saturating natural-number subtraction."""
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
    if type(configuration.label) is not int or not 0 <= configuration.label <= 2:
        raise ValueError("label must be in the range 0..2")
    if not all(_natural(value) for value in (
        configuration.left, configuration.right, configuration.output
    )):
        raise ValueError("registers and output must be natural numbers")


def exact_fuel(left: int, right: int) -> int:
    if not _natural(left) or not _natural(right):
        raise ValueError("operands must be natural numbers")
    if right <= left:
        return 2 * right + 1
    return 2 * left + 2


def step(configuration: Configuration) -> Configuration | None:
    """One deterministic transition; None means the terminal label was reached."""
    validate(configuration)
    if configuration.label == 0:
        if configuration.right == 0:
            return Configuration(2, configuration.left, 0, configuration.output)
        return Configuration(
            1, configuration.left, configuration.right - 1, configuration.output
        )
    if configuration.label == 1:
        if configuration.left == 0:
            return Configuration(2, 0, configuration.right, configuration.output)
        return Configuration(
            0, configuration.left - 1, configuration.right, configuration.output
        )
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
    if current.label == 2:
        return Result(Status.HALTED, current, transitions)
    return Result(Status.FUEL_EXHAUSTED, current, transitions)


def run_subtract(left: int, right: int, *, output: int = 0,
                 fuel: int | None = None) -> Result:
    if not all(_natural(value) for value in (left, right, output)):
        raise ValueError("operands and output must be natural numbers")
    budget = exact_fuel(left, right) if fuel is None else fuel
    return run_fuel(Configuration(0, left, right, output), budget)
