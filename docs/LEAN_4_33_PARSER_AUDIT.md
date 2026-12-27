# Lean 4.33.0 — grammar evidence for the static source audit

**Pinned upstream:** `leanprover/lean4`, tag `v4.33.0`  
**Purpose:** document the syntax assumptions used by `scripts/audit_lean.py`.  
**Scope warning:** this is a lexical source-hygiene checker, not Lean's parser, elaborator, or kernel.

## Verified grammar facts

| Feature | Upstream source | Consequence for the audit |
|---|---|---|
| Declaration modifiers | [Command.lean](https://github.com/leanprover/lean4/blob/v4.33.0/src/Lean/Parser/Command.lean#L101-L121) | Declaration modifiers include attributes, visibility, `protected`, `meta`/`noncomputable`, `unsafe`, and `partial`/`nonrec`. The axiom command is defined in the same parser module. |
| Axiom command | [Command.lean](https://github.com/leanprover/lean4/blob/v4.33.0/src/Lean/Parser/Command.lean#L194-L207) | The scanner must not assume that `axiom` can only appear without declaration modifiers. |
| Plain-string interpolation | [Term.lean](https://github.com/leanprover/lean4/blob/v4.33.0/src/Lean/Parser/Term.lean#L998-L1004), [Do.lean](https://github.com/leanprover/lean4/blob/v4.33.0/src/Lean/Parser/Do.lean) | `dbg_trace` accepts an `interpolatedStr termParser` argument, so the string need not have an `s!`/ `m!`/ `f!` prefix. |
| Interpolation braces and escapes | [StrInterpolation.lean](https://github.com/leanprover/lean4/blob/v4.33.0/src/Lean/Parser/StrInterpolation.lean#L11-L50) | Expressions inside braces are parsed as Lean terms; escaped braces are literal text. |
| Raw strings | [Basic.lean](https://github.com/leanprover/lean4/blob/v4.33.0/src/Lean/Parser/Basic.lean#L732-L805) | Raw-string bodies must be masked without interpreting their contents as Lean code. |
| Prefix interpolation macros | [ToString/Macro.lean](https://github.com/leanprover/lean4/blob/v4.33.0/src/Init/Data/ToString/Macro.lean), [Message.lean](https://github.com/leanprover/lean4/blob/v4.33.0/src/Lean/Message.lean), [Format/Macro.lean](https://github.com/leanprover/lean4/blob/v4.33.0/src/Init/Data/Format/Macro.lean) | `s!`, `m!`, and `f!` are recognized interpolation prefixes. |
| Meta imports | [Command.lean](https://github.com/leanprover/lean4/blob/v4.33.0/src/Lean/Parser/Command.lean) | `meta import` is a valid import form; it must participate in project import resolution and reachability. |

## Implemented checks

- The forbidden-declaration scanner recognizes `axiom` declarations preceded by attributes and the modifier family listed above.
- The import graph scanner recognizes ordinary, `public`, and `meta` imports.
- The lexical masker supports nested block comments, line comments, ordinary strings, raw strings, interpolation prefixes, nested interpolation expressions, and escaped interpolation braces.
- Plain-string interpolation is additionally recognized after selected built-in parser contexts: `dbg_trace`, `throwError`, `throwErrorAt`, `logNamedError`, `logNamedWarning`, `reportIssue!`, `reportEMatchIssue!`, and `trace_goal[...]`.
- A regression case ensures that the word `dbg_trace` inside an earlier ordinary string does not turn a later unrelated string into an interpolation.

## Limits and remaining risk

The checker does not run Lean's parser. Custom syntax extensions and user-defined macros may parse interpolated strings in contexts that the lexical scanner does not know about. The selected built-in contexts are based on the pinned Lean source, but this list is not a formal proof that every possible syntax extension is covered.

Therefore:
- a clean static audit is only SOURCE-CHECK evidence;
- it does not establish Lean syntax validity, elaboration, type correctness, theorem validity, or kernel acceptance;
- `lake build` on the exact pinned toolchain remains mandatory for Gate 0;
- a separate axiom-dependency/kernel audit remains mandatory for the formal proof gate.

## Current repository observation

The current AI-New tree contains 16 Lean files. A remote source scan after the import/modifier changes found all 16 modules reachable from `AINew`, with no unresolved project imports or forbidden lexical tokens. No interpolation syntax or `meta import` forms were found in the current project sources; the additional scanner cases harden handling of valid Lean 4.33.0 syntax for future contributions.

This observation is a static scan only and must not be reported as a Lean build or kernel proof.
