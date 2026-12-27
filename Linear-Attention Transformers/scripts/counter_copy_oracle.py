#!/usr/bin/env python3
"""Independent executable oracle for the additive, source-preserving copy macro."""
from __future__ import annotations

from dataclasses import dataclass
from enum import Enum


class Status(str, Enum):
    HALTED = "HALTED"
    FUEL_EXHAUSTED = "FUEL_EXHAUSTED"


@dataclass(frozen=True, slots=True)
class Configuration:
    label: int
    source: int
    destination: int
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
    if type(configuration.label) is not int or not 0 <= configuration.label <= 5:
        raise ValueError("label must be in the range 0..5")
    if not all(_natural(value) for value in (
        configuration.source,
        configuration.destination,
        configuration.scratch,
        configuration.output,
    )):
        raise ValueError("registers and output must be natural numbers")


def step(configuration: Configuration) -> Configuration | None:
    """One deterministic copy-machine transition; None means the halt label."""
    validate(configuration)
    label = configuration.label
    if label == 0:
        if configuration.source == 0:
            return Configuration(
                3, 0, configuration.destination, configuration.scratch,
                configuration.output,
            )
        return Configuration(
            1, configuration.source - 1, configuration.destination,
            configuration.scratch, configuration.output,
        )
    if label == 1:
        return Configuration(
            2, configuration.source, configuration.destination + 1,
            configuration.scratch, configuration.output,
        )
    if label == 2:
        return Configuration(
            0, configuration.source, configuration.destination,
            configuration.scratch + 1, configuration.output,
        )
    if label == 3:
        if configuration.scratch == 0:
            return Configuration(
                5, configuration.source, configuration.destination, 0,
                configuration.output,
            )
        return Configuration(
            4, configuration.source, configuration.destination,
            configuration.scratch - 1, configuration.output,
        )
    if label == 4:
        return Configuration(
            3, configuration.source + 1, configuration.destination,
            configuration.scratch, configuration.output,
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
    if current.label == 5:
        return Result(Status.HALTED, current, transitions)
    return Result(Status.FUEL_EXHAUSTED, current, transitions)


def run_copy(
    source: int,
    destination: int,
    *,
    output: int = 0,
    fuel: int | None = None,
) -> Result:
    if not all(_natural(value) for value in (source, destination, output)):
        raise ValueError("source, destination and output must be natural numbers")
    budget = 5 * source + 2 if fuel is None else fuel
    return run_fuel(Configuration(0, source, destination, 0, output), budget)
