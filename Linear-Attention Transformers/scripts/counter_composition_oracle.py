#!/usr/bin/env python3
"""Independent finite-state oracle for sequential counter-machine linking.

The first fragment stores its result in a designated counter. At its halt
label, the linked machine repeatedly decrements that register and increments
the second fragment's designated input register. Counter and label spaces
remain tagged and disjoint throughout execution.
"""
from __future__ import annotations

from dataclasses import dataclass
from enum import Enum

from scripts import counter_machine_oracle as base


class Phase(str, Enum):
    FIRST = "FIRST"
    TRANSFER = "TRANSFER"
    SECOND = "SECOND"


@dataclass(frozen=True, slots=True)
class LinkedMachine:
    first: base.Machine
    second: base.Machine
    first_result: int
    second_input: int

    def __post_init__(self) -> None:
        if not isinstance(self.first, base.Machine) or not isinstance(self.second, base.Machine):
            raise ValueError("both linked fragments must be counter machines")
        if type(self.first_result) is not int or not 0 <= self.first_result < self.first.counter_count:
            raise ValueError("first result register is outside the first counter store")
        if type(self.second_input) is not int or not 0 <= self.second_input < self.second.counter_count:
            raise ValueError("second input register is outside the second counter store")


@dataclass(frozen=True, slots=True)
class LinkedConfiguration:
    phase: Phase
    label: int
    return_label: int | None
    first_counters: tuple[int, ...]
    second_counters: tuple[int, ...]
    output: int


@dataclass(frozen=True, slots=True)
class LinkedRunResult:
    status: base.RunStatus
    configuration: LinkedConfiguration
    transitions: int


def initial_linked_configuration(
    machine: LinkedMachine,
    first_input: int,
    first_value: int,
) -> LinkedConfiguration:
    initial = base.initial_configuration(machine.first, first_input, first_value)
    return LinkedConfiguration(
        Phase.FIRST,
        machine.first.start,
        None,
        initial.counters,
        tuple(0 for _ in range(machine.second.counter_count)),
        initial.output,
    )


def validate_linked_configuration(
    machine: LinkedMachine,
    configuration: LinkedConfiguration,
) -> None:
    if not isinstance(configuration, LinkedConfiguration):
        raise ValueError("configuration must be a LinkedConfiguration")
    if not isinstance(configuration.phase, Phase):
        raise ValueError("configuration phase is invalid")
    if type(configuration.output) is not int or configuration.output < 0:
        raise ValueError("output must be a natural number")
    first = base.Configuration(0, configuration.first_counters, configuration.output)
    second = base.Configuration(0, configuration.second_counters, configuration.output)
    base.validate_configuration(machine.first, first)
    base.validate_configuration(machine.second, second)
    if configuration.phase is Phase.FIRST:
        if type(configuration.label) is not int or not 0 <= configuration.label < len(machine.first.instructions):
            raise ValueError("first-fragment label is outside its instruction table")
        if configuration.return_label is not None:
            raise ValueError("first-fragment state cannot carry a transfer return label")
    elif configuration.phase is Phase.TRANSFER:
        if type(configuration.label) is not int or configuration.label != 0:
            raise ValueError("transfer phase uses its return_label field")
        if type(configuration.return_label) is not int or not 0 <= configuration.return_label < len(machine.first.instructions):
            raise ValueError("transfer return label is outside the first instruction table")
    else:
        if type(configuration.label) is not int or not 0 <= configuration.label < len(machine.second.instructions):
            raise ValueError("second-fragment label is outside its instruction table")
        if configuration.return_label is not None:
            raise ValueError("second-fragment state cannot carry a transfer return label")


def linked_step(
    machine: LinkedMachine,
    configuration: LinkedConfiguration,
) -> LinkedConfiguration | None:
    validate_linked_configuration(machine, configuration)

    if configuration.phase is Phase.FIRST:
        instruction = machine.first.instructions[configuration.label]
        if isinstance(instruction, base.Halt):
            result_value = configuration.first_counters[machine.first_result]
            if result_value == 0:
                return LinkedConfiguration(
                    Phase.SECOND,
                    machine.second.start,
                    None,
                    configuration.first_counters,
                    configuration.second_counters,
                    configuration.output,
                )
            first_counters = list(configuration.first_counters)
            first_counters[machine.first_result] -= 1
            return LinkedConfiguration(
                Phase.TRANSFER,
                0,
                configuration.label,
                tuple(first_counters),
                configuration.second_counters,
                configuration.output,
            )

        current = base.Configuration(
            configuration.label,
            configuration.first_counters,
            configuration.output,
        )
        next_state = base.step(machine.first, current)
        if next_state is None:
            raise AssertionError("non-halt first instruction produced no successor")
        return LinkedConfiguration(
            Phase.FIRST,
            next_state.label,
            None,
            next_state.counters,
            configuration.second_counters,
            next_state.output,
        )

    if configuration.phase is Phase.TRANSFER:
        second_counters = list(configuration.second_counters)
        second_counters[machine.second_input] += 1
        return LinkedConfiguration(
            Phase.FIRST,
            configuration.return_label,
            None,
            configuration.first_counters,
            tuple(second_counters),
            configuration.output,
        )

    current = base.Configuration(
        configuration.label,
        configuration.second_counters,
        configuration.output,
    )
    next_state = base.step(machine.second, current)
    if next_state is None:
        return None
    return LinkedConfiguration(
        Phase.SECOND,
        next_state.label,
        None,
        configuration.first_counters,
        next_state.counters,
        next_state.output,
    )


def run_linked_fuel(
    machine: LinkedMachine,
    fuel: int,
    configuration: LinkedConfiguration,
) -> LinkedRunResult:
    if type(fuel) is not int or fuel < 0:
        raise ValueError("fuel must be a natural number")
    validate_linked_configuration(machine, configuration)
    current = configuration
    transitions = 0
    remaining = fuel
    while True:
        if remaining == 0:
            if current.phase is Phase.SECOND and isinstance(
                machine.second.instructions[current.label], base.Halt
            ):
                return LinkedRunResult(base.RunStatus.HALTED, current, transitions)
            return LinkedRunResult(base.RunStatus.FUEL_EXHAUSTED, current, transitions)
        next_state = linked_step(machine, current)
        if next_state is None:
            return LinkedRunResult(base.RunStatus.HALTED, current, transitions)
        current = next_state
        transitions += 1
        remaining -= 1


def register_identity_machine() -> base.Machine:
    """Consume input counter 0 and copy its value to result counter 1."""
    return base.Machine(
        counter_count=2,
        start=0,
        instructions=(
            base.ZeroOrDecrement(0, 3, 1),
            base.Increment(1, 0),
            base.Halt(),
            base.Halt(),
        ),
    )


def register_double_machine() -> base.Machine:
    """Consume input counter 0 and write twice its value to result counter 1."""
    return base.Machine(
        counter_count=3,
        start=0,
        instructions=(
            base.ZeroOrDecrement(0, 3, 1),
            base.Increment(2, 0),
            base.Halt(),
            base.ZeroOrDecrement(2, 6, 4),
            base.Increment(1, 5),
            base.Increment(1, 3),
            base.Halt(),
        ),
    )

class BoundaryKind(str, Enum):
    ZERO_EXIT = "ZERO_EXIT"
    TRANSFER = "TRANSFER"


def reverse_first_step(
    machine: LinkedMachine,
    configuration: LinkedConfiguration,
    next_configuration: LinkedConfiguration,
) -> base.Configuration:
    """Recover a source-machine step while the linker remains in FIRST phase."""
    validate_linked_configuration(machine, configuration)
    validate_linked_configuration(machine, next_configuration)
    if configuration.phase is not Phase.FIRST:
        raise ValueError("reverse_first_step requires a FIRST-phase source")
    instruction = machine.first.instructions[configuration.label]
    if isinstance(instruction, base.Halt):
        raise ValueError("a first-fragment halt is a linker boundary, not a component step")
    source = base.Configuration(
        configuration.label,
        configuration.first_counters,
        configuration.output,
    )
    successor = base.step(machine.first, source)
    if successor is None:
        raise ValueError("non-halt first instruction unexpectedly has no successor")
    expected = LinkedConfiguration(
        Phase.FIRST,
        successor.label,
        None,
        successor.counters,
        configuration.second_counters,
        successor.output,
    )
    if next_configuration != expected:
        raise ValueError("linked successor does not encode the original first-machine step")
    return successor


def reverse_second_step(
    machine: LinkedMachine,
    configuration: LinkedConfiguration,
    next_configuration: LinkedConfiguration,
) -> base.Configuration:
    """Recover a source-machine step while the linker remains in SECOND phase."""
    validate_linked_configuration(machine, configuration)
    validate_linked_configuration(machine, next_configuration)
    if configuration.phase is not Phase.SECOND:
        raise ValueError("reverse_second_step requires a SECOND-phase source")
    source = base.Configuration(
        configuration.label,
        configuration.second_counters,
        configuration.output,
    )
    successor = base.step(machine.second, source)
    if successor is None:
        raise ValueError("a second-fragment halt has no transition to reverse")
    expected = LinkedConfiguration(
        Phase.SECOND,
        successor.label,
        None,
        configuration.first_counters,
        successor.counters,
        successor.output,
    )
    if next_configuration != expected:
        raise ValueError("linked successor does not encode the original second-machine step")
    return successor


def reverse_transfer_step(
    machine: LinkedMachine,
    configuration: LinkedConfiguration,
    next_configuration: LinkedConfiguration,
) -> LinkedConfiguration:
    """Recover the unique transfer-controller successor."""
    validate_linked_configuration(machine, configuration)
    validate_linked_configuration(machine, next_configuration)
    if configuration.phase is not Phase.TRANSFER:
        raise ValueError("reverse_transfer_step requires a TRANSFER-phase source")
    second_counters = list(configuration.second_counters)
    second_counters[machine.second_input] += 1
    expected = LinkedConfiguration(
        Phase.FIRST,
        configuration.return_label,
        None,
        configuration.first_counters,
        tuple(second_counters),
        configuration.output,
    )
    if next_configuration != expected:
        raise ValueError("linked successor does not match the transfer increment and return")
    return expected


def classify_first_halt_boundary(
    machine: LinkedMachine,
    configuration: LinkedConfiguration,
    next_configuration: LinkedConfiguration,
) -> BoundaryKind:
    """Invert the first halt rewrite and distinguish the zero exit from a transfer cycle."""
    validate_linked_configuration(machine, configuration)
    validate_linked_configuration(machine, next_configuration)
    if configuration.phase is not Phase.FIRST:
        raise ValueError("halt-boundary classification requires a FIRST-phase source")
    if not isinstance(machine.first.instructions[configuration.label], base.Halt):
        raise ValueError("the first-fragment instruction is not halt")
    source_value = configuration.first_counters[machine.first_result]
    if source_value == 0:
        expected = LinkedConfiguration(
            Phase.SECOND,
            machine.second.start,
            None,
            configuration.first_counters,
            configuration.second_counters,
            configuration.output,
        )
        kind = BoundaryKind.ZERO_EXIT
    else:
        first_counters = list(configuration.first_counters)
        first_counters[machine.first_result] -= 1
        expected = LinkedConfiguration(
            Phase.TRANSFER,
            0,
            configuration.label,
            tuple(first_counters),
            configuration.second_counters,
            configuration.output,
        )
        kind = BoundaryKind.TRANSFER
    if next_configuration != expected:
        raise ValueError("linked successor does not match the first-halt boundary")
    return kind

@dataclass(frozen=True, slots=True)
class TransferCycle:
    """One complete decrement/increment cycle from a first-fragment halt."""

    halt_configuration: LinkedConfiguration
    transfer_configuration: LinkedConfiguration
    returned_configuration: LinkedConfiguration
    source_value_before: int


@dataclass(frozen=True, slots=True)
class LinkedTraceDecomposition:
    """Phase-aware decomposition of a bounded linked execution."""

    initial: LinkedConfiguration
    final: LinkedConfiguration
    status: base.RunStatus
    transitions: int
    first_trace: tuple[base.Configuration, ...]
    transfer_cycles: tuple[TransferCycle, ...]
    second_trace: tuple[base.Configuration, ...]
    pending_transfer: LinkedConfiguration | None
    entered_second: bool

    @property
    def first_transitions(self) -> int:
        return max(0, len(self.first_trace) - 1)

    @property
    def transfer_transitions(self) -> int:
        return 2 * len(self.transfer_cycles) + (1 if self.pending_transfer is not None else 0)

    @property
    def second_transitions(self) -> int:
        return max(0, len(self.second_trace) - 1)

    @property
    def boundary_transitions(self) -> int:
        return 1 if self.entered_second else 0

    @property
    def accounted_transitions(self) -> int:
        return (
            self.first_transitions
            + self.transfer_transitions
            + self.boundary_transitions
            + self.second_transitions
        )


def decompose_linked_execution(
    machine: LinkedMachine,
    fuel: int,
    configuration: LinkedConfiguration,
) -> LinkedTraceDecomposition:
    """Run and decompose a FIRST-phase linked execution into component traces and handoff cycles.

    The decomposition also represents partial executions: the first component
    may be unfinished, or the final decrement may have entered TRANSFER without
    executing its matching increment. No incomplete cycle is misreported as
    a completed transfer.
    """
    if type(fuel) is not int or fuel < 0:
        raise ValueError("fuel must be a natural number")
    validate_linked_configuration(machine, configuration)
    if configuration.phase is not Phase.FIRST:
        raise ValueError("decomposition must start in the FIRST phase")

    initial = configuration
    current = configuration
    remaining = fuel
    transitions = 0
    first_trace = [
        base.Configuration(current.label, current.first_counters, current.output)
    ]
    second_trace: list[base.Configuration] = []
    transfer_cycles: list[TransferCycle] = []
    pending_transfer: LinkedConfiguration | None = None
    entered_second = False

    while True:
        if remaining == 0:
            if current.phase is Phase.SECOND and isinstance(
                machine.second.instructions[current.label], base.Halt
            ):
                status = base.RunStatus.HALTED
            else:
                status = base.RunStatus.FUEL_EXHAUSTED
            break

        next_state = linked_step(machine, current)
        if next_state is None:
            status = base.RunStatus.HALTED
            break

        if current.phase is Phase.FIRST:
            instruction = machine.first.instructions[current.label]
            if isinstance(instruction, base.Halt):
                if next_state.phase is Phase.TRANSFER:
                    pending_transfer = current
                elif next_state.phase is Phase.SECOND:
                    entered_second = True
                    second_trace.append(
                        base.Configuration(
                            next_state.label,
                            next_state.second_counters,
                            next_state.output,
                        )
                    )
                else:
                    raise AssertionError("first halt transition entered an invalid phase")
            else:
                if next_state.phase is not Phase.FIRST:
                    raise AssertionError("ordinary first-component step left its namespace")
                first_trace.append(
                    base.Configuration(
                        next_state.label,
                        next_state.first_counters,
                        next_state.output,
                    )
                )
        elif current.phase is Phase.TRANSFER:
            if pending_transfer is None:
                raise AssertionError("transfer phase has no matching first-halt entry")
            if next_state.phase is not Phase.FIRST:
                raise AssertionError("transfer controller did not return to the first namespace")
            transfer_cycles.append(
                TransferCycle(
                    halt_configuration=pending_transfer,
                    transfer_configuration=current,
                    returned_configuration=next_state,
                    source_value_before=pending_transfer.first_counters[machine.first_result],
                )
            )
            pending_transfer = None
        else:
            if next_state.phase is not Phase.SECOND:
                raise AssertionError("second-component step left its namespace")
            second_trace.append(
                base.Configuration(
                    next_state.label,
                    next_state.second_counters,
                    next_state.output,
                )
            )

        current = next_state
        transitions += 1
        remaining -= 1

    result = LinkedTraceDecomposition(
        initial=initial,
        final=current,
        status=status,
        transitions=transitions,
        first_trace=tuple(first_trace),
        transfer_cycles=tuple(transfer_cycles),
        second_trace=tuple(second_trace),
        pending_transfer=pending_transfer,
        entered_second=entered_second,
    )
    if result.accounted_transitions != transitions:
        raise AssertionError(
            "phase decomposition did not account for every transition: "
            f"{result.accounted_transitions} != {transitions}"
        )
    return result

