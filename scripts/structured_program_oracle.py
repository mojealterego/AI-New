#!/usr/bin/env python3
"""Independent bounded oracle for structural partial-recursive programs.

The AST follows Mathlib's unary natural-number coding and Part-valued
constructors. A finite mu search limit is an experimental bound, not a proof
of mathematical divergence.
"""
from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from math import isqrt
from typing import TypeAlias


def natural(value: object) -> bool:
    return type(value) is int and value >= 0


def nat_pair(left: int, right: int) -> int:
    if not natural(left) or not natural(right):
        raise ValueError("pair components must be natural numbers")
    if left < right:
        return right * right + left
    return left * left + left + right


def nat_unpair(value: int) -> tuple[int, int]:
    if not natural(value):
        raise ValueError("pair code must be a natural number")
    root = isqrt(value)
    remainder = value - root * root
    if remainder < root:
        return remainder, root
    return root, remainder - root


@dataclass(frozen=True, slots=True)
class Zero:
    pass


@dataclass(frozen=True, slots=True)
class Successor:
    pass


@dataclass(frozen=True, slots=True)
class LeftProjection:
    pass


@dataclass(frozen=True, slots=True)
class RightProjection:
    pass


@dataclass(frozen=True, slots=True)
class Pair:
    left: Program
    right: Program


@dataclass(frozen=True, slots=True)
class Compose:
    outer: Program
    inner: Program


@dataclass(frozen=True, slots=True)
class PrimitiveRecursion:
    base: Program
    step: Program


@dataclass(frozen=True, slots=True)
class Mu:
    predicate: Program


Program: TypeAlias = (
    Zero | Successor | LeftProjection | RightProjection
    | Pair | Compose | PrimitiveRecursion | Mu
)


class Status(str, Enum):
    VALUE = "VALUE"
    FUEL_EXHAUSTED = "FUEL_EXHAUSTED"
    SEARCH_LIMIT = "SEARCH_LIMIT"


@dataclass(frozen=True, slots=True)
class Evaluation:
    status: Status
    value: int | None
    steps: int


@dataclass(slots=True)
class _Budget:
    remaining: int
    initial: int


def _evaluate(
    program: Program,
    argument: int,
    budget: _Budget,
    mu_limit: int,
) -> tuple[Status, int | None]:
    if budget.remaining == 0:
        return Status.FUEL_EXHAUSTED, None
    budget.remaining -= 1

    if isinstance(program, Zero):
        return Status.VALUE, 0
    if isinstance(program, Successor):
        return Status.VALUE, argument + 1
    if isinstance(program, LeftProjection):
        return Status.VALUE, nat_unpair(argument)[0]
    if isinstance(program, RightProjection):
        return Status.VALUE, nat_unpair(argument)[1]
    if isinstance(program, Pair):
        left_status, left_value = _evaluate(program.left, argument, budget, mu_limit)
        if left_status is not Status.VALUE:
            return left_status, None
        right_status, right_value = _evaluate(program.right, argument, budget, mu_limit)
        if right_status is not Status.VALUE:
            return right_status, None
        assert left_value is not None and right_value is not None
        return Status.VALUE, nat_pair(left_value, right_value)
    if isinstance(program, Compose):
        inner_status, inner_value = _evaluate(program.inner, argument, budget, mu_limit)
        if inner_status is not Status.VALUE:
            return inner_status, None
        assert inner_value is not None
        return _evaluate(program.outer, inner_value, budget, mu_limit)
    if isinstance(program, PrimitiveRecursion):
        left, count = nat_unpair(argument)
        status, accumulator = _evaluate(program.base, left, budget, mu_limit)
        if status is not Status.VALUE:
            return status, None
        assert accumulator is not None
        for index in range(count):
            recursive_argument = nat_pair(left, nat_pair(index, accumulator))
            status, next_value = _evaluate(
                program.step, recursive_argument, budget, mu_limit
            )
            if status is not Status.VALUE:
                return status, None
            assert next_value is not None
            accumulator = next_value
        return Status.VALUE, accumulator
    if isinstance(program, Mu):
        for candidate in range(mu_limit + 1):
            predicate_argument = nat_pair(argument, candidate)
            status, predicate_value = _evaluate(
                program.predicate, predicate_argument, budget, mu_limit
            )
            if status is not Status.VALUE:
                return status, None
            assert predicate_value is not None
            if predicate_value == 0:
                return Status.VALUE, candidate
        return Status.SEARCH_LIMIT, None
    raise TypeError(f"unsupported program node: {type(program).__name__}")


def evaluate(
    program: Program,
    argument: int,
    *,
    fuel: int = 10_000,
    mu_limit: int = 1_000,
) -> Evaluation:
    if not isinstance(program, (
        Zero, Successor, LeftProjection, RightProjection,
        Pair, Compose, PrimitiveRecursion, Mu,
    )):
        raise ValueError("program has an unsupported AST node")
    if not natural(argument):
        raise ValueError("program argument must be a natural number")
    if not natural(fuel):
        raise ValueError("fuel must be a non-negative integer")
    if not natural(mu_limit):
        raise ValueError("mu_limit must be a non-negative integer")
    budget = _Budget(fuel, fuel)
    status, value = _evaluate(program, argument, budget, mu_limit)
    return Evaluation(status, value, budget.initial - budget.remaining)


ZERO = Zero()
SUCC = Successor()
LEFT = LeftProjection()
RIGHT = RightProjection()
