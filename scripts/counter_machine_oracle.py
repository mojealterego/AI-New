#!/usr/bin/env python3
"""Independent executable oracle for the finite counter-machine semantics.

The instruction and fuel contracts mirror AINew/Machine/Counter.lean.
This is a Python reference model, not a Lean parser, elaborator, or kernel checker.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from enum import Enum
from typing import TypeAlias


def _natural(value: object) -> bool:
    return type(value) is int and value >= 0


@dataclass(frozen=True, slots=True)
class Increment:
    counter: int
    next_label: int


@dataclass(frozen=True, slots=True)
class ZeroOrDecrement:
    counter: int
    zero_branch: int
    positive_branch: int


@dataclass(frozen=True, slots=True)
class Emit:
    next_label: int


@dataclass(frozen=True, slots=True)
class Halt:
    pass


Instruction: TypeAlias = Increment | ZeroOrDecrement | Emit | Halt


@dataclass(frozen=True, slots=True)
class Machine:
    counter_count: int
    start: int
    instructions: tuple[Instruction, ...]

    def __post_init__(self) -> None:
        if not _natural(self.counter_count) or self.counter_count < 1:
            raise ValueError("counter_count must be a positive integer")
        if not isinstance(self.instructions, tuple) or not self.instructions:
            raise ValueError("instructions must be a non-empty tuple")
        if not _natural(self.start) or self.start >= len(self.instructions):
            raise ValueError("start label is outside the instruction table")
        label_count = len(self.instructions)
        for instruction in self.instructions:
            if isinstance(instruction, Increment):
                if not _natural(instruction.counter) or instruction.counter >= self.counter_count:
                    raise ValueError("increment counter is outside the counter store")
                if not _natural(instruction.next_label) or instruction.next_label >= label_count:
                    raise ValueError("increment destination is outside the instruction table")
            elif isinstance(instruction, ZeroOrDecrement):
                if not _natural(instruction.counter) or instruction.counter >= self.counter_count:
                    raise ValueError("test counter is outside the counter store")
                if (not _natural(instruction.zero_branch) or instruction.zero_branch >= label_count
                        or not _natural(instruction.positive_branch)
                        or instruction.positive_branch >= label_count):
                    raise ValueError("test destination is outside the instruction table")
            elif isinstance(instruction, Emit):
                if not _natural(instruction.next_label) or instruction.next_label >= label_count:
                    raise ValueError("emit destination is outside the instruction table")
            elif not isinstance(instruction, Halt):
                raise ValueError(f"unknown instruction type: {type(instruction).__name__}")


@dataclass(frozen=True, slots=True)
class Configuration:
    label: int
    counters: tuple[int, ...]
    output: int


class RunStatus(str, Enum):
    HALTED = "HALTED"
    FUEL_EXHAUSTED = "FUEL_EXHAUSTED"


@dataclass(frozen=True, slots=True)
class RunResult:
    status: RunStatus
    configuration: Configuration
    transitions: int


def validate_configuration(machine: Machine, configuration: Configuration) -> None:
    if not isinstance(configuration, Configuration):
        raise ValueError("configuration must be a Configuration")
    if not _natural(configuration.label) or configuration.label >= len(machine.instructions):
        raise ValueError("configuration label is outside the instruction table")
    if not isinstance(configuration.counters, tuple) or len(configuration.counters) != machine.counter_count:
        raise ValueError("counter store must be a tuple with exactly counter_count entries")
    if any(not _natural(value) for value in configuration.counters):
        raise ValueError("counter values must be non-negative integers")
    if not _natural(configuration.output):
        raise ValueError("output must be a non-negative integer")


def initial_configuration(machine: Machine, input_counter: int, input_value: int) -> Configuration:
    if not _natural(input_counter) or input_counter >= machine.counter_count:
        raise ValueError("input counter is outside the counter store")
    if not _natural(input_value):
        raise ValueError("input value must be a non-negative integer")
    counters = tuple(input_value if index == input_counter else 0
                     for index in range(machine.counter_count))
    return Configuration(machine.start, counters, 0)


def step(machine: Machine, configuration: Configuration) -> Configuration | None:
    """Perform exactly the transition defined by Counter.step; None means halt."""
    validate_configuration(machine, configuration)
    instruction = machine.instructions[configuration.label]
    if isinstance(instruction, Halt):
        return None
    if isinstance(instruction, Increment):
        counters = list(configuration.counters)
        counters[instruction.counter] += 1
        return Configuration(instruction.next_label, tuple(counters), configuration.output)
    if isinstance(instruction, ZeroOrDecrement):
        current = configuration.counters[instruction.counter]
        if current == 0:
            return Configuration(instruction.zero_branch, configuration.counters, configuration.output)
        counters = list(configuration.counters)
        counters[instruction.counter] -= 1
        return Configuration(instruction.positive_branch, tuple(counters), configuration.output)
    if isinstance(instruction, Emit):
        return Configuration(instruction.next_label, configuration.counters, configuration.output + 1)
    raise AssertionError("validated instruction type became unreachable")


Token: TypeAlias = tuple


def next_token(machine: Machine, configuration: Configuration) -> Token | None:
    """Return the MachineToken encoding of the next transition, or None at halt."""
    validate_configuration(machine, configuration)
    instruction = machine.instructions[configuration.label]
    if isinstance(instruction, Increment):
        return ("step", instruction.next_label, ("increment", instruction.counter))
    if isinstance(instruction, ZeroOrDecrement):
        if configuration.counters[instruction.counter] == 0:
            return ("step", instruction.zero_branch, ("noop",))
        return ("step", instruction.positive_branch, ("decrement", instruction.counter))
    if isinstance(instruction, Emit):
        return ("step", instruction.next_label, ("emit",))
    return None


def apply_token(
    machine: Machine,
    input_counter: int,
    configuration: Configuration,
    token: Token,
) -> Configuration:
    """Mirror MachineToken.label/operation and Operation.apply, including Nat subtraction."""
    validate_configuration(machine, configuration)
    if not _natural(input_counter) or input_counter >= machine.counter_count:
        raise ValueError("input counter is outside the counter store")
    if token == ("bos",):
        destination, operation = machine.start, ("noop",)
    elif token == ("input",):
        destination, operation = machine.start, ("increment", input_counter)
    elif isinstance(token, tuple) and len(token) == 3 and token[0] == "step":
        _, destination, operation = token
        if not _natural(destination) or destination >= len(machine.instructions):
            raise ValueError("token destination is outside the instruction table")
    else:
        raise ValueError(f"invalid machine token: {token!r}")

    if not isinstance(operation, tuple) or not operation or not isinstance(operation[0], str):
        raise ValueError(f"invalid operation token: {operation!r}")
    kind = operation[0]
    counters = list(configuration.counters)
    if kind in {"noop", "emit"} and len(operation) == 1:
        pass
    elif kind in {"increment", "decrement"} and len(operation) == 2:
        counter = operation[1]
        if not _natural(counter) or counter >= machine.counter_count:
            raise ValueError("operation token counter is outside the counter store")
        if kind == "increment":
            counters[counter] += 1
        else:
            counters[counter] = max(0, counters[counter] - 1)
    else:
        raise ValueError(f"unknown operation token: {operation!r}")
    output = configuration.output + int(kind == "emit")
    return Configuration(destination, tuple(counters), output)


def token_operation_is_legal(configuration: Configuration, token: Token) -> bool:
    """Check the Lean Legal predicate for a well-formed machine token."""
    if token == ("bos",) or token == ("input",):
        return True
    if not (isinstance(token, tuple) and len(token) == 3 and token[0] == "step"):
        return False
    operation = token[2]
    if not isinstance(operation, tuple) or not operation:
        return False
    kind = operation[0]
    if kind in {"noop", "emit"}:
        return len(operation) == 1
    if kind in {"increment", "decrement"} and len(operation) == 2:
        counter = operation[1]
        if not _natural(counter) or counter >= len(configuration.counters):
            return False
        return kind == "increment" or configuration.counters[counter] > 0
    return False


def token_is_stop(machine: Machine, token: Token) -> bool:
    if token == ("bos",) or token == ("input",):
        label = machine.start
    elif isinstance(token, tuple) and len(token) == 3 and token[0] == "step":
        label = token[1]
        if not _natural(label) or label >= len(machine.instructions):
            raise ValueError("token label is outside the instruction table")
    else:
        raise ValueError(f"invalid machine token: {token!r}")
    return isinstance(machine.instructions[label], Halt)


def run_fuel(machine: Machine, fuel: int, configuration: Configuration) -> RunResult:
    """Run at most fuel transitions, inspecting halt even when fuel reaches zero."""
    if not _natural(fuel):
        raise ValueError("fuel must be a non-negative integer")
    validate_configuration(machine, configuration)
    current = configuration
    transitions = 0
    remaining = fuel
    while True:
        instruction = machine.instructions[current.label]
        if remaining == 0:
            if isinstance(instruction, Halt):
                return RunResult(RunStatus.HALTED, current, transitions)
            return RunResult(RunStatus.FUEL_EXHAUSTED, current, transitions)
        successor = step(machine, current)
        if successor is None:
            return RunResult(RunStatus.HALTED, current, transitions)
        current = successor
        transitions += 1
        remaining -= 1


def identity_machine() -> Machine:
    """Transfer the input to a scratch counter, then emit it unchanged."""
    return Machine(
        counter_count=2,
        start=0,
        instructions=(
            ZeroOrDecrement(0, 3, 1),
            Increment(1, 0),
            Halt(),
            ZeroOrDecrement(1, 5, 4),
            Emit(3),
            Halt(),
        ),
    )


def double_machine() -> Machine:
    """Transfer input to a scratch counter, emitting twice per unit."""
    return Machine(
        counter_count=2,
        start=0,
        instructions=(
            ZeroOrDecrement(0, 3, 1),
            Increment(1, 0),
            Halt(),
            ZeroOrDecrement(1, 6, 4),
            Emit(5),
            Emit(3),
            Halt(),
        ),
    )


def addition_machine() -> Machine:
    """Add two input counters into a scratch counter and emit the sum."""
    return Machine(
        counter_count=3,
        start=0,
        instructions=(
            ZeroOrDecrement(0, 2, 1),
            Increment(2, 0),
            ZeroOrDecrement(1, 4, 3),
            Increment(2, 2),
            ZeroOrDecrement(2, 6, 5),
            Emit(4),
            Halt(),
        ),
    )


def run_identity(value: int, fuel: int | None = None) -> RunResult:
    machine = identity_machine()
    budget = 4 * value + 2 if fuel is None else fuel
    return run_fuel(machine, budget, initial_configuration(machine, 0, value))


def run_double(value: int, fuel: int | None = None) -> RunResult:
    machine = double_machine()
    budget = 5 * value + 2 if fuel is None else fuel
    return run_fuel(machine, budget, initial_configuration(machine, 0, value))


def run_addition(left: int, right: int, fuel: int | None = None) -> RunResult:
    machine = addition_machine()
    initial = Configuration(0, (left, right, 0), 0)
    budget = 4 * left + 4 * right + 3 if fuel is None else fuel
    return run_fuel(machine, budget, initial)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-input", type=int, default=16)
    args = parser.parse_args()
    if not _natural(args.max_input):
        raise SystemExit("--max-input must be a non-negative integer")
    cases = 0
    for value in range(args.max_input + 1):
        identity = run_identity(value)
        doubled = run_double(value)
        if identity.status is not RunStatus.HALTED or identity.configuration.output != value:
            raise AssertionError(("identity", value, identity))
        if doubled.status is not RunStatus.HALTED or doubled.configuration.output != 2 * value:
            raise AssertionError(("double", value, doubled))
        cases += 2
    for left in range(args.max_input + 1):
        for right in range(args.max_input + 1):
            result = run_addition(left, right)
            if result.status is not RunStatus.HALTED or result.configuration.output != left + right:
                raise AssertionError(("addition", left, right, result))
            cases += 1
    print("Counter-machine semantic oracle: PASS")
    print(f"input_bound: {args.max_input}")
    print(f"identity_and_double_cases: {2 * (args.max_input + 1)}")
    print(f"addition_cases: {(args.max_input + 1) ** 2}")
    print(f"machine_cases: {cases}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
