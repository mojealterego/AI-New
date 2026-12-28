# Four-register multiplication macro

## Contract

`AINew/Machine/CounterArithmetic.lean` introduces a deterministic
four-register counter machine using only zero/decrement, increment and halt.

Its ABI is:

| Register | Role | Final condition |
|---:|---|---|
| 0 | Multiplicand (a) | Preserved |
| 1 | Multiplier (b) | Zero |
| 2 | Accumulator/result (r) | (r+a\cdot b) |
| 3 | Scratch | Zero |

The global `Configuration.output` field is preserved because the machine
does not execute `Emit`.

The mathematical contract is:

\[
(a,b,r,0,O) \longmapsto (a,0,r+a b,0,O).
\]

## Controller layout

| Label | Instruction | Meaning |
|---:|---|---|
| 0 | `zeroOrDecrement(1, 7, 1)` | Consume one multiplier unit or exit |
| 1 | `zeroOrDecrement(0, 4, 2)` | Begin additive copy of multiplicand |
| 2 | `increment(2, 3)` | Increment accumulator |
| 3 | `increment(3, 1)` | Increment scratch and repeat source loop |
| 4 | `zeroOrDecrement(3, 0, 5)` | Begin restoring multiplicand |
| 5 | `increment(0, 4)` | Restore multiplicand |
| 6–7 | `halt` | Terminal labels |

Each multiplier iteration:
1. decrements multiplier once;
2. runs a complete source-preserving additive pass from multiplicand to
   accumulator, using scratch;
3. restores multiplicand and clears scratch;
4. returns to the outer multiplier test.

## Exact transition budget

A single additive pass costs (5a+2) transitions:
- source-to-accumulator/scratch pass: (3a+1);
- source restoration and scratch clearing: (2a+1).

Each outer iteration adds one multiplier decrement, so it costs (5a+3).
A final zero test enters the halt label:

\[
T_{mul}(a,b)=b(5a+3)+1.
\]

The Lean declarations are:
- `multiply_copy_forward_steps`;
- `multiply_copy_restore_steps`;
- `multiply_copy_steps`;
- `multiply_steps`;
- `multiply_prefix_steps`;
- `runFuel_multiply_exact`;
- `runFuel_multiply_one_short`;
- `multiply_steps_result`;
- `multiply_part_correct`.

The one-short theorem reaches label 0 with multiplier and scratch zero, but
does not execute the final outer zero-test. The exact theorem reaches label 7.

## Result arithmetic

`multiplyAccumulator` is the structural repeated-addition recurrence.
`multiplyAccumulator_eq` proves that it equals
`accumulator + multiplicand * multiplier`.

`multiply_steps_result` converts the exact bounded trace into the
register-valued `RegisterBigStep` relation.
`multiply_part_correct` then proves membership in
`runUntilHaltRegister`.

## Independent Python oracle

`scripts/counter_arithmetic_oracle.py` independently implements the
eight-label controller and bounded execution. Its six unittest methods cover:
- exact fuel and output for operand values 0–12 and three accumulators;
- one-short fuel for operand values 0–9;
- multiplicand preservation, multiplier consumption, scratch clearing and
  additive accumulator semantics for a 20×15 operand grid;
- zero-multiplier and zero-multiplicand boundaries;
- rejection of negative, boolean and non-integral values;
- deterministic transitions and halt behavior.

The isolated test module passed **6/6 normally** and **6/6 under `python -O`**.
Both Python files passed `py_compile`. The complete repository suite has not
been run as one checkout.

## Cantor compiler boundary

This macro supplies multiplication for later construction of
`Nat.pair` and related arithmetic. It does not yet implement:
- comparison and maximum/minimum;
- Cantor pairing `Nat.pair`;
- inverse decoding `Nat.unpair` / integer square root;
- compiler lowering of either projection or the Pair AST constructor.

Lean 4.33.0 elaboration, `lake build` and kernel replay remain **NOT RUN**.
The Lean declarations are SOURCE-READY, not PROOF-PASS.
