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
| Prefix interpolation macros | [ToString/Macro.lean](https://github.com/leanprover/lean4/blob/v4.33.0/src/Init/Data/ToString/Macro.lean), [Message.lean](https://github.com/leanprover/lean4/blob/v4.33.0/src/Lean/Message.lean), [Format/Macro.lean](https://github.com/leanprover/lean4/blob/v4.33.0/src/Init/Data/Format/Macro.lean), [Lake DSL Syntax.lean](https://github.com/leanprover/lean4/blob/v4.33.0/src/lake/Lake/DSL/Syntax.lean#L402-L412) | `s!`, `m!`, `f!`, and Lake's scoped `v!` version literal are recognized interpolation prefixes. |
| Additional interpolation contexts | [Term.lean](https://github.com/leanprover/lean4/blob/v4.33.0/src/Lean/Parser/Term.lean#L998-L1004), [Exception.lean](https://github.com/leanprover/lean4/blob/v4.33.0/src/Lean/Exception.lean#L259-L270), [ErrorExplanation.lean](https://github.com/leanprover/lean4/blob/v4.33.0/src/Lean/Elab/ErrorExplanation.lean#L23-L46), [MacroTrace.lean](https://github.com/leanprover/lean4/blob/v4.33.0/src/Init/MacroTrace.lean#L20-L21), [Trace.lean](https://github.com/leanprover/lean4/blob/v4.33.0/src/Lean/Util/Trace.lean#L399), [IO.lean](https://github.com/leanprover/lean4/blob/v4.33.0/src/Init/System/IO.lean#L1814-L1818) | Built-in parser/macro contexts include `dbg_trace`, `throwError`, `throwErrorAt`, `throwNamedError`, `throwNamedErrorAt`, `logNamedError`/`Warning` and `At` variants, `trace_goal[...]`, `Macro.trace[...]`, `trace[...]`, and `println!`. The scanner recognizes the quoted-string forms in those contexts when the context token and string occur on the same source line. |
| Meta imports | [Command.lean](https://github.com/leanprover/lean4/blob/v4.33.0/src/Lean/Parser/Command.lean) | `meta import` is a valid import form; it must participate in project import resolution and reachability. |

## Implemented checks

- The forbidden-declaration scanner recognizes `axiom` declarations preceded by attributes and the modifier family listed above.
- The import graph scanner recognizes ordinary, `public`, and `meta` imports.
- The lexical masker supports nested block comments, line comments, ordinary strings, raw strings, interpolation prefixes (`s!`, `m!`, `f!`, scoped Lake `v!`), nested interpolation expressions, and escaped interpolation braces.
- Plain-string interpolation is additionally recognized after selected built-in parser/macro contexts: `dbg_trace`, `throwError`/`throwErrorAt`, `throwNamedError`/`throwNamedErrorAt`, `logNamedError`/`logNamedWarning` and `At` variants, `reportIssue!`/`reportDbgIssue!`, `reportEMatchIssue!`, `trace_goal[...]`, `Macro.trace[...]`, `trace[...]`, and `println!`.
- A regression case ensures that the word `dbg_trace` inside an earlier ordinary string does not turn a later unrelated string into an interpolation.

## Limits and remaining risk

The checker does not run Lean's parser. The parser-context heuristic is deliberately line-local; a built-in interpolation whose command token and string literal are separated by a newline may not be recognized by this lexical pass. Custom syntax extensions and user-defined macros may parse interpolated strings in contexts that the lexical scanner does not know about. The selected built-in contexts are based on the pinned Lean source, but this list is not a formal proof that every possible syntax extension is covered. User-defined macros and syntax extensions can introduce additional `interpolatedStr` contexts; additions must be backed by the pinned grammar and accompanied by regression tests.

Therefore:
- a clean static audit is only SOURCE-CHECK evidence;
- it does not establish Lean syntax validity, elaboration, type correctness, theorem validity, or kernel acceptance;
- `lake build` on the exact pinned toolchain remains mandatory for Gate 0;
- a separate axiom-dependency/kernel audit remains mandatory for the formal proof gate.

## Current repository observation

The current AI-New tree contains 16 Lean files. A latest remote source scan found all 16 modules reachable from `AINew`, checked 38 project-import occurrences, and found no unresolved project imports or forbidden lexical tokens. No interpolation syntax or `meta import` forms were found in the current project sources; the additional scanner cases harden handling of valid Lean 4.33.0 syntax for future contributions.

This observation is a static scan only and must not be reported as a Lean build or kernel proof.

### Additional interpolation-context coverage

The parser-context scanner was expanded after reviewing these additional pinned files:

- `src/Lean/Parser/Term.lean`: `throwNamedError`, `throwNamedErrorAt` and the built-in `dbg_trace` parser.
- `src/Lean/Elab/ErrorExplanation.lean`: interpolation expansion for named error and warning commands.
- `src/Init/MacroTrace.lean`: `Macro.trace[category] ...`.
- `src/Lean/Util/Trace.lean`: `trace[category] ...`.
- `src/Init/System/IO.lean`: `println! ...`.
- `src/lake/Lake/DSL/Syntax.lean`: scoped `v!"..."` version literal.

The scanner recognizes the corresponding quoted-string contexts and the `v!` prefix. Prefix tokens may be separated from the opening quote by whitespace or a masked block comment. Targeted parser-context checks: 11/11 regex cases passed. A separate 32-case lexical smoke probe covered all those contexts plus Lake `v!`, ordinary-string false positives, escaped braces, raw strings and prefixed interpolation. The full twenty-seven-method unittest suite still requires a fresh run; these targeted probes do not replace it.
