# Simultaneous minimum/maximum counter macro

## Contract

`AINew/Machine/CounterMinMax.lean` implements a four-register counter
machine that computes both extrema in one traversal.

Initial registers:
- R0 = left operand (a);
- R1 = right operand (b);
- R2 = initial minimum accumulator (m);
- R3 = initial maximum accumulator (M).

Final registers:
- R0 = 0;
- R1 = 0;
- R2 = (m + \min(a,b));
- R3 = (M + \max(a,b));
- the global Emit history is unchanged.

Both input registers are consumed. The accumulators are additive, so the
macro composes naturally with previously computed partial results.

## Algorithm

The paired loop processes one unit from each input:
1. decrement left;
2. decrement right;
3. increment minimum;
4. increment maximum;
5. repeat.

When one input is exhausted, a residual loop consumes the remaining larger
operand and increments only the maximum accumulator. The other accumulator
stops changing.

No comparison opcode, max/min opcode, scratch register or primitive
arithmetic operation is assumed.

## Exact transition count

Every paired unit costs four transitions. Every unpaired unit costs two
transitions, followed by two terminal controller tests. Therefore:

\[
T(a,b)=4\min(a,b)+2|a-b|+2
      =2(a+b)+2.
\]

The Lean module proves:
- `counterMin_eq_nat_min` and `counterMax_eq_nat_max`: the machine's result functions are definitionally connected to Mathlib's `Nat.min` and `Nat.max` contracts;
- `counterMin_succ_succ` and `counterMax_succ_succ`;
- `minMax_drain_right_steps` and `minMax_drain_left_steps`;
- `minMax_steps`: exact trace for arbitrary initial accumulators;
- `runFuel_minMax_exact`: exact bounded execution;
- `minMax_part_correct_min` and `minMax_part_correct_max`: both output
  registers are defined in the register-valued `Part` semantics.

## Independent Python oracle

`scripts/counter_minmax_oracle.py` models the same nine-label controller.
Seven tests cover:
- exact result and fuel over operands 0–40, with two accumulator presets;
- one-short endpoint over all operand pairs 0–24;
- comparison with Python's built-in min/max over a 61×61 grid;
- destructive input consumption and additive accumulators;
- zero-operand boundaries;
- validation of input, accumulator, output and fuel;
- deterministic transitions and terminal behavior.

The isolated test module passed **7/7 normally** and **7/7 under `python -O`**;
both Python files passed `py_compile`. The complete repository suite has not
been run as one checkout.

## Compiler boundary

The macro computes min and max as a reusable machine primitive; it is not
yet wired into `compileSupported`. The Cantor pairing formula still needs
squaring, addition, branch selection and its exact connection to Mathlib's
`Nat.pair`. Since this macro consumes both inputs, a caller that needs to
reuse them must apply the source-preserving copy primitive first.

Lean 4.33.0 elaboration, `lake build` and kernel replay remain **NOT RUN**.
The declarations are SOURCE-READY, not PROOF-PASS.
