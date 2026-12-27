#!/usr/bin/env python3
"""Independent finite-state oracle for AI-New Route A and Route B.

This simulator is an executable cross-check of the abstract machine/token
contract and the published route score formulas. It is not a Lean parser,
proof checker, implementation of the neural-network kernels, or substitute
for Lean elaboration and kernel verification.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from typing import TypeAlias

Instruction: TypeAlias = tuple
Operation: TypeAlias = tuple
Token: TypeAlias = tuple
Configuration: TypeAlias = tuple[int, tuple[int, ...], int]


def _is_natural(value: object) -> bool:
    """Reject booleans as indices/counts even though bool subclasses int."""
    return type(value) is int and value >= 0


@dataclass(frozen=True, slots=True)
class Machine:
    """Finite counter machine used by the independent executable oracle."""

    start: int
    instructions: tuple[Instruction, ...]

    def __post_init__(self) -> None:
        if not isinstance(self.instructions, tuple) or not self.instructions:
            raise ValueError("instructions must be a non-empty tuple")
        if not _is_natural(self.start) or self.start >= len(self.instructions):
            raise ValueError("machine start label is outside its instruction table")

        # Validate tuple shape before reading positional fields. This prevents
        # malformed encodings such as ("inc",) from leaking IndexError.
        label_count = len(self.instructions)
        for instruction in self.instructions:
            if not isinstance(instruction, tuple) or not instruction:
                raise ValueError(f"invalid instruction encoding: {instruction!r}")
            kind = instruction[0]
            if kind == "inc" and len(instruction) == 3:
                _, counter, target = instruction
                if not _is_natural(counter) or not _is_natural(target):
                    raise ValueError(f"invalid increment instruction: {instruction}")
                if target >= label_count:
                    raise ValueError(f"invalid increment destination: {instruction}")
            elif kind == "test" and len(instruction) == 4:
                _, counter, zero, positive = instruction
                if not all(_is_natural(value) for value in (counter, zero, positive)):
                    raise ValueError(f"invalid test instruction: {instruction}")
                if zero >= label_count or positive >= label_count:
                    raise ValueError(f"invalid test destination: {instruction}")
            elif kind == "emit" and len(instruction) == 2:
                target = instruction[1]
                if not _is_natural(target) or target >= label_count:
                    raise ValueError(f"invalid emit destination: {instruction}")
            elif kind == "halt" and len(instruction) == 1:
                continue
            else:
                raise ValueError(f"invalid instruction encoding: {instruction}")

        # Counter IDs are zero-based; gaps are permitted because unused slots
        # can still be present in a caller-provided configuration.


def validate_configuration(machine: Machine, config: Configuration) -> None:
    """Validate a machine configuration before indexing or arithmetic."""
    if not isinstance(config, tuple) or len(config) != 3:
        raise ValueError("configuration must be a (label, counters, output) tuple")
    label, counters, output = config
    if not _is_natural(label) or label >= len(machine.instructions):
        raise ValueError("configuration label is outside the machine")
    if not isinstance(counters, tuple) or any(not _is_natural(value) for value in counters):
        raise ValueError("counter store must be a tuple of non-negative integers")
    required_counters = [
        instruction[1]
        for instruction in machine.instructions
        if instruction[0] in {"inc", "test"}
    ]
    if required_counters and len(counters) <= max(required_counters):
        raise ValueError("counter store does not contain every machine counter")
    if not _is_natural(output):
        raise ValueError("output count must be a non-negative integer")


def instruction_space(counter_count: int, label_count: int) -> list[Instruction]:
    if not _is_natural(counter_count) or counter_count < 1:
        raise ValueError("counter_count must be a positive integer")
    if not _is_natural(label_count) or label_count < 1:
        raise ValueError("label_count must be a positive integer")
    values: list[Instruction] = []
    values.extend(("inc", counter, target)
                  for counter in range(counter_count)
                  for target in range(label_count))
    values.extend(("test", counter, zero, positive)
                  for counter in range(counter_count)
                  for zero in range(label_count)
                  for positive in range(label_count))
    values.extend(("emit", target) for target in range(label_count))
    values.append(("halt",))
    return values


def token_space(counter_count: int, label_count: int) -> list[Token]:
    if not _is_natural(counter_count) or counter_count < 1:
        raise ValueError("counter_count must be a positive integer")
    if not _is_natural(label_count) or label_count < 1:
        raise ValueError("label_count must be a positive integer")
    operations: list[Operation] = [("noop",)]
    operations.extend(("inc", counter) for counter in range(counter_count))
    operations.extend(("dec", counter) for counter in range(counter_count))
    operations.append(("emit",))
    tokens: list[Token] = [("bos",), ("input",)]
    tokens.extend(("step", label, operation)
                  for label in range(label_count)
                  for operation in operations)
    return tokens


def zero_branch_token(machine: Machine, label: int) -> Token | None:
    instruction = machine.instructions[label]
    if instruction[0] == "inc":
        _, counter, target = instruction
        return ("step", target, ("inc", counter))
    if instruction[0] == "test":
        _, _counter, zero, _positive = instruction
        return ("step", zero, ("noop",))
    if instruction[0] == "emit":
        _, target = instruction
        return ("step", target, ("emit",))
    return None


def positive_branch_token(machine: Machine, label: int) -> Token | None:
    instruction = machine.instructions[label]
    if instruction[0] == "inc":
        _, counter, target = instruction
        return ("step", target, ("inc", counter))
    if instruction[0] == "test":
        _, counter, _zero, positive = instruction
        return ("step", positive, ("dec", counter))
    if instruction[0] == "emit":
        _, target = instruction
        return ("step", target, ("emit",))
    return None


def next_token(machine: Machine, config: Configuration) -> Token | None:
    validate_configuration(machine, config)
    label, counters, _output = config
    instruction = machine.instructions[label]
    if instruction[0] == "inc" or instruction[0] == "emit":
        return positive_branch_token(machine, label)
    if instruction[0] == "test":
        counter = instruction[1]
        if counters[counter] == 0:
            return zero_branch_token(machine, label)
        return positive_branch_token(machine, label)
    return None


def apply_operation(operation: Operation, counters: tuple[int, ...]) -> tuple[int, ...]:
    if not isinstance(operation, tuple) or not operation:
        raise ValueError(f"invalid operation encoding: {operation!r}")
    if not isinstance(counters, tuple) or any(not _is_natural(value) for value in counters):
        raise ValueError("counter store must be a tuple of non-negative integers")
    kind = operation[0]
    if not isinstance(kind, str):
        raise ValueError(f"unknown operation encoding: {operation}")
    if kind in {"noop", "emit"}:
        if len(operation) != 1:
            raise ValueError(f"invalid operation encoding: {operation}")
        return counters
    if kind not in {"inc", "dec"} or len(operation) != 2:
        raise ValueError(f"unknown operation encoding: {operation}")
    counter = operation[1]
    if not _is_natural(counter) or counter >= len(counters):
        raise ValueError(f"operation references an unknown counter: {operation}")
    updated = list(counters)
    if kind == "inc":
        updated[counter] += 1
    else:
        if updated[counter] <= 0:
            raise ValueError("illegal decrement: selected counter is zero")
        updated[counter] -= 1
    return tuple(updated)


def apply_token(machine: Machine, input_counter: int,
                config: Configuration, token: Token) -> Configuration:
    validate_configuration(machine, config)
    _label, counters, output = config
    if not _is_natural(input_counter) or input_counter >= len(counters):
        raise ValueError("input counter is outside the counter store")
    if token == ("bos",):
        destination, operation = machine.start, ("noop",)
    elif token == ("input",):
        destination, operation = machine.start, ("inc", input_counter)
    elif isinstance(token, tuple) and len(token) == 3 and token[0] == "step":
        _, destination, operation = token
        if not _is_natural(destination) or destination >= len(machine.instructions):
            raise ValueError(f"token destination is outside the machine: {token}")
    else:
        raise ValueError(f"unknown token encoding: {token}")
    updated_counters = apply_operation(operation, counters)
    updated_output = output + int(operation[0] == "emit")
    return destination, updated_counters, updated_output


def machine_step(machine: Machine, config: Configuration) -> Configuration | None:
    validate_configuration(machine, config)
    label, counters, output = config
    instruction = machine.instructions[label]
    if instruction[0] == "halt":
        return None
    if instruction[0] == "inc":
        _, counter, target = instruction
        updated = list(counters)
        updated[counter] += 1
        return target, tuple(updated), output
    if instruction[0] == "test":
        _, counter, zero, positive = instruction
        if counters[counter] == 0:
            return zero, counters, output
        updated = list(counters)
        updated[counter] -= 1
        return positive, tuple(updated), output
    if instruction[0] == "emit":
        _, target = instruction
        return target, counters, output + 1
    raise AssertionError(instruction)


def route_a_score(machine: Machine, label: int,
                  counters: tuple[int, ...], candidate: Token) -> int:
    validate_configuration(machine, (label, counters, 0))
    score = int(positive_branch_token(machine, label) == candidate)
    for current_label, instruction in enumerate(machine.instructions):
        tested_counter = instruction[1] if instruction[0] == "test" else None
        zero_feature = int(
            current_label == label
            and tested_counter is not None
            and counters[tested_counter] == 0
        )
        if zero_feature:
            score += int(zero_branch_token(machine, current_label) == candidate)
            score -= int(positive_branch_token(machine, current_label) == candidate)
    return score


def decision_value(increments: int, decrements: int) -> Fraction:
    if not _is_natural(increments) or not _is_natural(decrements):
        raise ValueError("increment and decrement counts must be non-negative")
    half = Fraction(1, 2)
    return (
        Fraction(3, 2) * (1 - half ** increments)
        - (1 - half ** decrements)
        - Fraction(1, 2)
    )


def route_b_score(machine: Machine, label: int,
                  increments: tuple[int, ...], decrements: tuple[int, ...],
                  candidate: Token) -> Fraction:
    if not _is_natural(label) or label >= len(machine.instructions):
        raise ValueError("score label is outside the machine")
    if not isinstance(increments, tuple) or any(not _is_natural(value) for value in increments):
        raise ValueError("increment store must be a tuple of non-negative integers")
    if not isinstance(decrements, tuple) or any(not _is_natural(value) for value in decrements):
        raise ValueError("decrement store must be a tuple of non-negative integers")
    if len(increments) != len(decrements):
        raise ValueError("increment and decrement stores must have equal length")
    zero = zero_branch_token(machine, label)
    positive = positive_branch_token(machine, label)
    successor = int(candidate == zero or candidate == positive)
    sign = int(candidate == positive) - int(candidate == zero)
    instruction = machine.instructions[label]
    if instruction[0] == "test":
        tested = instruction[1]
        if tested >= len(increments):
            raise ValueError("tested counter is outside the memory stores")
        value = decision_value(increments[tested], decrements[tested])
    else:
        value = Fraction(-1, 2)
    return Fraction(successor) + value * sign


def enumerate_machines(counter_count: int, label_count: int) -> list[Machine]:
    instructions = instruction_space(counter_count, label_count)
    return [
        Machine(start, instruction_table)
        for start in range(label_count)
        for instruction_table in product(instructions, repeat=label_count)
    ]


def exhaustive_check(counter_count: int = 2, label_count: int = 2,
                      counter_max: int = 1, decrement_max: int = 1) -> dict[str, int]:
    """Cross-check token semantics and both route score functions exhaustively."""
    if not _is_natural(counter_count) or counter_count < 1:
        raise ValueError("counter_count must be a positive integer")
    if not _is_natural(label_count) or label_count < 1:
        raise ValueError("label_count must be a positive integer")
    if not _is_natural(counter_max) or not _is_natural(decrement_max):
        raise ValueError("counter_max and decrement_max must be non-negative integers")
    machines = enumerate_machines(counter_count, label_count)
    tokens = token_space(counter_count, label_count)
    configurations_checked = 0
    route_b_states_checked = 0
    for machine in machines:
        for label in range(label_count):
            for counters in product(range(counter_max + 1), repeat=counter_count):
                config: Configuration = (label, counters, 3)
                next_state = machine_step(machine, config)
                token = next_token(machine, config)
                if token is None:
                    if next_state is not None:
                        raise AssertionError("halt instruction produced a machine successor")
                else:
                    if apply_token(machine, 0, config, token) != next_state:
                        raise AssertionError((machine, config, token, next_state))
                    route_a_winner_score = route_a_score(machine, label, counters, token)
                    if route_a_winner_score != 1:
                        raise AssertionError(("Route A winner score", machine, config, token))
                    for candidate in tokens:
                        if candidate != token and not route_a_score(
                            machine, label, counters, candidate
                        ) < route_a_winner_score:
                            raise AssertionError(
                                ("Route A strict winner", machine, config, token, candidate)
                            )
                    for decrements in product(
                        range(decrement_max + 1), repeat=counter_count
                    ):
                        increments = tuple(
                            counters[index] + decrements[index]
                            for index in range(counter_count)
                        )
                        winner_score = route_b_score(
                            machine, label, increments, decrements, token
                        )
                        for candidate in tokens:
                            if candidate != token and not route_b_score(
                                machine, label, increments, decrements, candidate
                            ) < winner_score:
                                raise AssertionError(
                                    (
                                        "Route B strict winner", machine, config,
                                        increments, decrements, token, candidate,
                                    )
                                )
                        route_b_states_checked += 1
                configurations_checked += 1
    return {
        "machines": len(machines),
        "configurations": configurations_checked,
        "route_b_score_states": route_b_states_checked,
        "candidate_scores_checked": route_b_states_checked * len(tokens),
    }


def verify_delta_memory(max_writes: int = 128) -> int:
    """Check both heads, their exact count invariant and the decision sign."""
    if not _is_natural(max_writes):
        raise ValueError("max_writes must be a non-negative integer")
    up_state = Fraction(0)
    down_state = Fraction(0)
    increments = 0
    decrements = 0
    counter = 0
    checks = 0
    half = Fraction(1, 2)
    for write_index in range(max_writes + 1):
        expected_up = 1 - half ** increments
        expected_down = 1 - half ** decrements
        if up_state != expected_up or down_state != expected_down:
            raise AssertionError(
                (write_index, up_state, expected_up, down_state, expected_down)
            )
        if increments != counter + decrements:
            raise AssertionError((write_index, increments, counter, decrements))
        decision = decision_value(increments, decrements)
        if abs(decision) > 2:
            raise AssertionError((write_index, decision))
        if counter == 0 and not decision < 0:
            raise AssertionError((write_index, counter, decision))
        if counter > 0 and not decision > 0:
            raise AssertionError((write_index, counter, decision))
        checks += 1
        if write_index == max_writes:
            break
        if counter == 0 or write_index % 2 == 0:
            up_state = up_state + half * (1 - up_state)
            increments += 1
            counter += 1
        else:
            down_state = down_state + half * (1 - down_state)
            decrements += 1
            counter -= 1
    return checks


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--counter-count", type=int, default=2)
    parser.add_argument("--label-count", type=int, default=2)
    parser.add_argument("--counter-max", type=int, default=1)
    parser.add_argument("--decrement-max", type=int, default=1)
    parser.add_argument("--memory-writes", type=int, default=128)
    args = parser.parse_args()
    result = exhaustive_check(
        counter_count=args.counter_count,
        label_count=args.label_count,
        counter_max=args.counter_max,
        decrement_max=args.decrement_max,
    )
    result["delta_memory_checks"] = verify_delta_memory(args.memory_writes)
    print("Independent Route-A/Route-B simulation: PASS")
    for key, value in result.items():
        print(f"{key}: {value}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
