#!/usr/bin/env python3
"""Independent reference machine for additive register multiplication."""
from __future__ import annotations

from dataclasses import dataclass
from enum import Enum


class Status(str, Enum):
    HALTED = "HALTED"
    FUEL_EXHAUSTED = "FUEL_EXHAUSTED"


@dataclass(frozen=True, slots=True)
class Configuration:
    label: int
    multiplicand: int
    multiplier: int
    accumulator: int
    scratch: int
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
    if type(configuration.label) is not int or not 0 <= configuration.label <= 7:
        raise ValueError("label must be in the range 0..7")
    registers = (
        configuration.multiplicand,
        configuration.multiplier,
        configuration.accumulator,
        configuration.scratch,
        configuration.output,
    )
    if not all(_natural(value) for value in registers):
        raise ValueError("registers and output must be natural numbers")


def step(configuration: Configuration) -> Configuration | None:
    """One deterministic transition; None denotes either halt label 6 or 7."""
    validate(configuration)
    label = configuration.label
    if label == 0:
        if configuration.multiplier == 0:
            return Configuration(
                7, configuration.multiplicand, 0,
                configuration.accumulator, 0, configuration.output,
            )
        return Configuration(
            1, configuration.multiplicand, configuration.multiplier - 1,
            configuration.accumulator, 0, configuration.output,
        )
    if label == 1:
        if configuration.multiplicand == 0:
            return Configuration(
                4, 0, configuration.multiplier,
                configuration.accumulator, configuration.scratch,
                configuration.output,
            )
        return Configuration(
            2, configuration.multiplicand - 1, configuration.multiplier,
            configuration.accumulator, configuration.scratch,
            configuration.output,
        )
    if label == 2:
        return Configuration(
            3, configuration.multiplicand, configuration.multiplier,
            configuration.accumulator + 1, configuration.scratch,
            configuration.output,
        )
    if label == 3:
        return Configuration(
            1, configuration.multiplicand, configuration.multiplier,
            configuration.accumulator, configuration.scratch + 1,
            configuration.output,
        )
    if label == 4:
        if configuration.scratch == 0:
            return Configuration(
                0, configuration.multiplicand, configuration.multiplier,
                configuration.accumulator, 0, configuration.output,
            )
        return Configuration(
            5, configuration.multiplicand, configuration.multiplier,
            configuration.accumulator, configuration.scratch - 1,
            configuration.output,
        )
    if label == 5:
        return Configuration(
            4, configuration.multiplicand + 1, configuration.multiplier,
            configuration.accumulator, configuration.scratch,
            configuration.output,
        )
    return None


def run_fuel(initial: Configuration, fuel: int) -> Result:
    if not _natural(fuel):
        raise ValueError("fuel must be a non-negative integer")
    validate(initial)
    current = initial
    remaining = fuel
    transitions = 0
    while remaining > 0:
        successor = step(current)
        if successor is None:
            return Result(Status.HALTED, current, transitions)
        current = successor
        remaining -= 1
        transitions += 1
    if current.label in (6, 7):
        return Result(Status.HALTED, current, transitions)
    return Result(Status.FUEL_EXHAUSTED, current, transitions)


def multiplication_budget(multiplicand: int, multiplier: int) -> int:
    if not _natural(multiplicand) or not _natural(multiplier):
        raise ValueError("multiplicand and multiplier must be natural numbers")
    return multiplier * (5 * multiplicand + 3) + 1


def run_multiply(
    multiplicand: int,
    multiplier: int,
    accumulator: int = 0,
    output: int = 0,
    fuel: int | None = None,
) -> Result:
    if not all(_natural(value) for value in (
        multiplicand, multiplier, accumulator, output
    )):
        raise ValueError("registers and output must be natural numbers")
    budget = (
        multiplication_budget(multiplicand, multiplier)
        if fuel is None else fuel
    )
    return run_fuel(
        Configuration(0, multiplicand, multiplier, accumulator, 0, output),
        budget,
    )
