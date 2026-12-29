# Saturating subtraction counter macro

## Contract

`AINew/Machine/CounterSubtract.lean` implements natural subtraction using
only zero/decrement, increment-free control flow and halt.

Initial registers:
- R0 = left operand (a);
- R1 = right operand (b);
- global output history (O).

Final registers:
- R0 = `Nat.sub a b` (saturating subtraction);
- R1 = `Nat.sub b (a+1)` (the residual after the deliberate unmatched
  right decrement);
- output history = (O).

The macro is destructive: it consumes the paired units from both inputs.
It does not claim to preserve either original operand.

## Controller

| Label | Instruction | Meaning |
|---:|---|---|
| 0 | `zeroOrDecrement(R1, 2, 1)` | Stop if right is zero; otherwise decrement right |
| 1 | `zeroOrDecrement(R0, 2, 0)` | Stop if left is zero; otherwise decrement left |
| 2 | `halt` | Terminal state |

The controller always decrements right before testing/decrementing left.
When right reaches zero, the next label-0 test halts with the remaining left
value. When left reaches zero first, one final right decrement is performed
before label 1 detects zero and halts. That unmatched decrement is deliberate
and is reflected in the R1 residual contract.

## Exact transition count

[
T(a,b)=
egin{cases}
2b+1 & ble a,\\
2a+2 & b>a.
end{cases}
]

The Lean module proves:
- `subtractFuel_succ_succ`: recurrence for positive paired operands;
- `subtract_steps`: exact finite trace and both final register values;
- `runFuel_subtract_exact`: exact bounded termination;
- `subtract_part_correct`: result membership in register-valued `Part`.

## Independent Python oracle

`scripts/counter_subtract_oracle.py` independently models all three labels.
The seven tests cover:
- exact execution over all pairs 0–40;
- exact one-short predecessor state over all pairs 0–40;
- natural saturating subtraction over a 60×60 grid;
- exact right residual over a 30×30 grid;
- unchanged Emit history;
- invalid input/fuel rejection;
- deterministic transitions and terminal behavior.

The isolated test module passed **7/7 normally** and **7/7 under `python -O`**;
both Python files passed `py_compile`. The complete repository suite has not
been run as one checkout.

## Composition boundary

This is a destructive arithmetic primitive. A caller that needs original
operands must duplicate them first with the source-preserving copy macro.
The result is suitable for subsequent register arithmetic, but this module
does not yet claim a Cantor-pair or full AST compiler theorem.

Lean 4.33.0 elaboration, `lake build` and kernel replay remain **NOT RUN**.
The declarations are SOURCE-READY, not PROOF-PASS.
