# Source-preserving natural-number comparison macro

## Contract

`AINew/Machine/CounterCompare.lean` introduces a six-register counter
machine that compares two natural numbers without destroying either input.

For initial registers:

- R0 = left operand (a);
- R1 = right operand (b);
- R2 = initial left scratch (s_a);
- R3 = initial right scratch (s_b);
- R4 = result code, initially zero;
- R5 = permanent zero sentinel.

The machine returns:

| Relation | Result register R4 |
|---|---:|
| (a<b) | 0 |
| (a=b) | 1 |
| (a>b) | 2 |

It restores the two input registers to (a+s_a) and (b+s_b), clears both
scratch registers and preserves the global Emit history.

With the compiler ABI's required zero scratch inputs, the two operands are
fully preserved. The nonzero-scratch generalization is useful for compositional
proofs because the recursive comparison phase accumulates consumed units in
the scratch registers before restoring them.

## Algorithm

The first phase compares the operands by paired decrement:
1. test/decrement the left register;
2. increment left scratch;
3. test/decrement the right register;
4. increment right scratch;
5. repeat while both operands are positive.

When one side reaches zero, the controller records LT, EQ or GT in R4.
A permanent zero sentinel provides an unconditional controller transition
without mutating any data register.

The restoration phase transfers right scratch back to the right operand, then
left scratch back to the left operand. Both scratch registers finish at zero.

## Exact transition cost

For initial scratch values (s_a,s_b):

\[
T(a,b,s_a,s_b)=
\begin{cases}
8a+8+2s_a+2s_b & a<b,\\
8a+5+2s_a+2s_b & a=b,\\
8b+9+2s_a+2s_b & a>b.
\end{cases}
\]

The comparison code is:

\[
C(a,b)=
\begin{cases}
0 & a<b,\\
1 & a=b,\\
2 & a>b.
\end{cases}
\]

The Lean module proves:
- `compareCode_succ_succ`: comparison is invariant when both operands are incremented;
- `compareFuel_succ_succ`: four paired-decrement transitions reduce the remaining cost to the predecessor operands;
- `compare_restore_right_steps`;
- `compare_restore_left_steps`;
- `compare_restore_steps`;
- `compare_steps_aux` and `compare_steps`: every finite comparison has an exact trace;
- `runFuel_compare_exact`: the exact budget reaches the halt label;
- `compare_part_correct`: the result code is defined in register-valued Part semantics.

## Independent Python oracle

`scripts/counter_compare_oracle.py` independently models the 15-label
controller. Its six test methods cover:
- 10,000 exact executions for operands 0–24 and scratch values 0–3;
- 768 one-short executions for operands 0–15 and multiple scratch combinations;
- all three ordering outcomes;
- restoration of nonzero initial scratch values;
- validation of natural-number inputs and the permanent zero sentinel;
- deterministic transitions and terminal behavior.

The deterministic transition model was cross-checked over 10,000 input/scratch
combinations and 768 one-short boundaries. Full checkout-wide unittest and
Lean kernel execution remain separate verification obligations.

## Cantor compiler boundary

This comparison macro supplies the order test required by the branch in
Mathlib's Cantor pairing formula:

`Nat.pair a b = if a < b then b*b+a else a*a+a+b`.

It does not yet compute either polynomial branch, maximum/minimum or the
inverse `Nat.unpair` square-root decode. The projections and Pair AST
constructor remain fail-closed in `compileSupported` until those arithmetic
macros and their semantic theorems are complete.

Lean 4.33.0 elaboration, `lake build` and kernel replay have not run in the
current environment. The declarations are SOURCE-READY, not PROOF-PASS.

## Decoding the machine result

The output code is tied directly to the mathematical order relations:
- `compareCode_eq_zero_iff`: result `0` iff `left < right`;
- `compareCode_eq_one_iff`: result `1` iff `left = right`;
- `compareCode_eq_two_iff`: result `2` iff `right < left`.

These equivalences let later compiler branches consume the machine result without reimplementing or guessing the comparison semantics.
