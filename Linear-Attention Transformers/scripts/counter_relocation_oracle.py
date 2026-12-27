#!/usr/bin/env python3
"""Independent oracle for embedding a counter machine in a disjoint namespace.

The Lean embedding maps source counters/labels to Option.some and reserves
Option.none for the surrounding compiler. This executable model represents
those tags as a +1 offset with slot/label zero reserved.
"""
from __future__ import annotations

from scripts import counter_machine_oracle as base


def lift_instruction(instruction: base.Instruction) -> base.Instruction:
    if isinstance(instruction, base.Increment):
        return base.Increment(instruction.counter + 1, instruction.next_label + 1)
    if isinstance(instruction, base.ZeroOrDecrement):
        return base.ZeroOrDecrement(
            instruction.counter + 1,
            instruction.zero_branch + 1,
            instruction.positive_branch + 1,
        )
    if isinstance(instruction, base.Emit):
        return base.Emit(instruction.next_label + 1)
    if isinstance(instruction, base.Halt):
        return base.Halt()
    raise TypeError(f"unsupported instruction: {type(instruction).__name__}")


def lift_machine(machine: base.Machine) -> base.Machine:
    return base.Machine(
        counter_count=machine.counter_count + 1,
        start=machine.start + 1,
        instructions=(base.Halt(),) + tuple(
            lift_instruction(instruction) for instruction in machine.instructions
        ),
    )


def lift_configuration(configuration: base.Configuration) -> base.Configuration:
    return base.Configuration(
        label=configuration.label + 1,
        counters=(0,) + configuration.counters,
        output=configuration.output,
    )


def lift_result(result: base.RunResult) -> base.RunResult:
    return base.RunResult(
        status=result.status,
        configuration=lift_configuration(result.configuration),
        transitions=result.transitions,
    )


def step_commutes(
    machine: base.Machine,
    configuration: base.Configuration,
) -> bool:
    lifted_step = base.step(lift_machine(machine), lift_configuration(configuration))
    original_step = base.step(machine, configuration)
    expected = None if original_step is None else lift_configuration(original_step)
    return lifted_step == expected


def run_fuel_commutes(
    machine: base.Machine,
    fuel: int,
    configuration: base.Configuration,
) -> bool:
    original = base.run_fuel(machine, fuel, configuration)
    lifted = base.run_fuel(
        lift_machine(machine),
        fuel,
        lift_configuration(configuration),
    )
    return lifted == lift_result(original)
