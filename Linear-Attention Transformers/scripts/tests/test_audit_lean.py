from __future__ import annotations

import importlib.util
import re
import tempfile
import unittest
from pathlib import Path


SCRIPT = Path(__file__).resolve().parents[1] / "audit_lean.py"
SPEC = importlib.util.spec_from_file_location("audit_lean", SCRIPT)
if SPEC is None or SPEC.loader is None:
    raise RuntimeError(f"Cannot load audit module at {SCRIPT}")
audit_lean = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(audit_lean)


def create_project(root: Path) -> None:
    (root / "AINew").mkdir(parents=True)
    (root / "lean-toolchain").write_text(
        "leanprover/lean4:v4.33.0\n", encoding="utf-8"
    )
    (root / "lakefile.toml").write_text(
        'name = "AINew"\n'
        'defaultTargets = ["AINew"]\n'
        '\n'
        '[[require]]\n'
        'name = "mathlib"\n'
        'git = "https://github.com/leanprover-community/mathlib4.git"\n'
        'rev = "db584cd6d46c92f209a44c0f1c829460d327499d"\n'
        '\n'
        '[[lean_lib]]\n'
        'name = "AINew"\n',
        encoding="utf-8",
    )
    (root / "AINew.lean").write_text(
        "import AINew.Core\n", encoding="utf-8"
    )
    (root / "AINew" / "Core.lean").write_text(
        "def safeValue : Nat := 7\n", encoding="utf-8"
    )


class LeanAuditTests(unittest.TestCase):
    def test_nested_comments_and_strings_are_ignored(self) -> None:
        source = (
            '/- outer sorry /- inner axiom -/ still comment -/\n'
            'def message : String := "sorry axiom admit"\n'
            '-- unsafe def fake := 1\n'
            'def safeValue : Nat := 7\n'
        )
        masked, errors = audit_lean.mask_non_code(source)
        self.assertEqual(errors, [])
        self.assertNotRegex(masked, r"\b(sorry|axiom|admit|unsafe)\b")
        self.assertIn("def safeValue", masked)

    def test_clean_project_passes(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            create_project(root)
            report = audit_lean.audit(root)
            self.assertEqual(report["result"], "PASS", report["errors"])
            self.assertEqual(report["lean_files"], 2)
            self.assertEqual(report["modules_reachable_from_default_target"], 2)

    def test_forbidden_proof_shortcuts_are_rejected(self) -> None:
        forbidden_sources = (
            ("theorem bad : True := by\n  sorry\n", "sorry tactic/token"),
            ("theorem bad : True := by\n  exact sorryAx True\n", "direct sorryAx reference"),
            ("theorem bad : True := by\n  admit\n", "admit tactic/token"),
            ("axiom bad : True\n", "axiom declaration"),
            ("unsafe axiom bad : True\n", "axiom declaration"),
            ("public axiom bad : True\n", "axiom declaration"),
            ("@[simp] public axiom bad : True\n", "axiom declaration"),
            ("noncomputable unsafe axiom bad : True\n", "axiom declaration"),
            ("meta axiom bad : True\n", "axiom declaration"),
            ("@[simp,\n  instance] unsafe axiom bad : True\n", "axiom declaration"),
            ("partial axiom bad : True\n", "axiom declaration"),
            ("nonrec axiom bad : True\n", "axiom declaration"),
            ("@[simp] unsafe axiom bad : True\n", "axiom declaration"),
            ("unsafe def bad : Nat := 0\n", "unsafe declaration"),
            ("partial def bad : Nat := 0\n", "partial definition"),
            ("opaque bad : Nat\n", "opaque declaration"),
        )
        for source, expected_issue in forbidden_sources:
            with self.subTest(source=source):
                with tempfile.TemporaryDirectory() as directory:
                    root = Path(directory)
                    create_project(root)
                    (root / "AINew" / "Core.lean").write_text(source, encoding="utf-8")
                    report = audit_lean.audit(root)
                    self.assertEqual(report["result"], "FAIL")
                    self.assertTrue(
                        any(item["issue"] == expected_issue for item in report["errors"]),
                        report["errors"],
                    )

    def test_unresolved_project_import_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            create_project(root)
            (root / "AINew.lean").write_text(
                "meta import AINew.Missing\n", encoding="utf-8"
            )
            report = audit_lean.audit(root)
            self.assertTrue(
                any(item["issue"] == "unresolved project import" for item in report["errors"]),
                report["errors"],
            )

    def test_unreachable_module_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            create_project(root)
            (root / "AINew" / "Orphan.lean").write_text(
                "def orphan : Nat := 3\n", encoding="utf-8"
            )
            report = audit_lean.audit(root)
            self.assertTrue(
                any(item["issue"] == "Lean source is not reachable from AINew default target"
                    for item in report["errors"]),
                report["errors"],
            )

    def test_missing_dependency_pin_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            create_project(root)
            (root / "lakefile.toml").write_text(
                'name = "AINew"\ndefaultTargets = ["AINew"]\n',
                encoding="utf-8",
            )
            report = audit_lean.audit(root)
            self.assertTrue(
                any(item["issue"] == "exactly one Mathlib dependency declaration is required"
                    for item in report["errors"]),
                report["errors"],
            )

    def test_comment_and_string_keywords_do_not_fail_a_project(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            create_project(root)
            (root / "AINew" / "Core.lean").write_text(
                '/- sorry /- axiom -/ admit -/\n'
                'def message : String := "sorry admit axiom unsafe"\n'
                'def safeValue : Nat := 7\n',
                encoding="utf-8",
            )
            report = audit_lean.audit(root)
            self.assertEqual(report["result"], "PASS", report["errors"])

    def test_unterminated_string_is_reported(self) -> None:
        _, errors = audit_lean.mask_non_code('def message : String := "never closed')
        self.assertEqual(errors, ["unterminated string literal"])
        _, raw_errors = audit_lean.mask_non_code('def message : String := r#"never closed')
        self.assertEqual(raw_errors, ["unterminated raw string literal"])

    def test_unterminated_comment_is_reported(self) -> None:
        _, errors = audit_lean.mask_non_code("def value := 1\n/- never closed")
        self.assertEqual(errors, ["unterminated block comment"])


    def test_comment_only_dependency_pin_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            create_project(root)
            lakefile = (root / "lakefile.toml").read_text(encoding="utf-8")
            lakefile = lakefile.replace(
                'rev = "db584cd6d46c92f209a44c0f1c829460d327499d"\n',
                '# rev = "db584cd6d46c92f209a44c0f1c829460d327499d"\n',
            )
            (root / "lakefile.toml").write_text(lakefile, encoding="utf-8")
            report = audit_lean.audit(root)
            self.assertTrue(
                any(item["issue"] == "Mathlib revision does not match the project's exact pin"
                    for item in report["errors"]),
                report["errors"],
            )

    def test_wrong_mathlib_revision_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            create_project(root)
            lakefile = (root / "lakefile.toml").read_text(encoding="utf-8")
            lakefile = lakefile.replace("db584cd6d46c92f209a44c0f1c829460d327499d", "0" * 40)
            (root / "lakefile.toml").write_text(lakefile, encoding="utf-8")
            report = audit_lean.audit(root)
            self.assertTrue(
                any(item["issue"] == "Mathlib revision does not match the project's exact pin"
                    for item in report["errors"]),
                report["errors"],
            )

    def test_wrong_toolchain_release_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            create_project(root)
            (root / "lean-toolchain").write_text("leanprover/lean4:v4.32.0\n", encoding="utf-8")
            report = audit_lean.audit(root)
            self.assertTrue(
                any(item["issue"] == "toolchain does not match the project's pinned Lean release"
                    for item in report["errors"]),
                report["errors"],
            )

    def test_invalid_lakefile_toml_is_reported(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            create_project(root)
            (root / "lakefile.toml").write_text('name = "AINew"\nname = "duplicate"\n', encoding="utf-8")
            report = audit_lean.audit(root)
            self.assertTrue(
                any(item["issue"] == "invalid TOML" for item in report["errors"]),
                report["errors"],
            )

    def test_default_target_comment_does_not_count(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            create_project(root)
            lakefile = (root / "lakefile.toml").read_text(encoding="utf-8")
            lakefile = lakefile.replace('defaultTargets = ["AINew"]', '# defaultTargets = ["AINew"]\ndefaultTargets = ["Other"]')
            (root / "lakefile.toml").write_text(lakefile, encoding="utf-8")
            report = audit_lean.audit(root)
            self.assertTrue(
                any(item["issue"] == "default target AINew is not declared in parsed TOML"
                    for item in report["errors"]),
                report["errors"],
            )


    def test_wrong_mathlib_upstream_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            create_project(root)
            lakefile = (root / "lakefile.toml").read_text(encoding="utf-8")
            lakefile = lakefile.replace(
                "https://github.com/leanprover-community/mathlib4.git",
                "https://example.invalid/mathlib4.git",
            )
            (root / "lakefile.toml").write_text(lakefile, encoding="utf-8")
            report = audit_lean.audit(root)
            self.assertTrue(
                any(item["issue"] == "Mathlib git URL does not match the approved upstream"
                    for item in report["errors"]),
                report["errors"],
            )


    def test_interpolation_text_is_ignored_but_expression_is_scanned(self) -> None:
        for prefix in ("s!", "m!", "f!", "v!"):
            for separator in ("", " ", " /- gap comment -/ "):
                with self.subTest(prefix=prefix, separator=separator):
                    source = f'def message := {prefix}{separator}"literal sorry {{by sorry}}"\n'
                    masked, errors = audit_lean.mask_non_code(source)
                    self.assertEqual(errors, [])
                    self.assertEqual(len(re.findall(r"\bsorry\b", masked)), 1)

    def test_nested_interpolation_and_inner_strings_are_scanned_correctly(self) -> None:
        source = 'def message := s!"outer {s!"inner {sorry}"} then {("sorry")}"\n'
        masked, errors = audit_lean.mask_non_code(source)
        self.assertEqual(errors, [])
        self.assertEqual(len(re.findall(r"\bsorry\b", masked)), 1)

    def test_escaped_interpolation_brace_is_literal_text(self) -> None:
        source = 'def message := s!"literal \\{ sorry }"\n'
        masked, errors = audit_lean.mask_non_code(source)
        self.assertEqual(errors, [])
        self.assertNotRegex(masked, r"\bsorry\b")

    def test_raw_string_contents_are_ignored(self) -> None:
        source = 'def message := r#"sorry axiom admit"#\n'
        masked, errors = audit_lean.mask_non_code(source)
        self.assertEqual(errors, [])
        self.assertNotRegex(masked, r"\b(sorry|axiom|admit)\b")

    def test_unterminated_interpolation_is_reported(self) -> None:
        _, errors = audit_lean.mask_non_code('def message := s!"value {sorry')
        self.assertIn("unterminated interpolation expression", errors)
        self.assertIn("unterminated interpolated string literal", errors)


    def test_meta_import_dependency_is_reachable(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            create_project(root)
            (root / "AINew" / "Core.lean").write_text(
                "meta import AINew.Helper\n\ndef safeValue : Nat := 7\n",
                encoding="utf-8",
            )
            (root / "AINew" / "Helper.lean").write_text(
                "def helperValue : Nat := 9\n",
                encoding="utf-8",
            )
            report = audit_lean.audit(root)
            self.assertEqual(report["result"], "PASS", report["errors"])
            self.assertEqual(report["lean_files"], 3)
            self.assertEqual(report["modules_reachable_from_default_target"], 3)


    def test_plain_string_interpolation_contexts_are_scanned(self) -> None:
        for source in (
            'def result := dbg_trace "value {sorry}"\n',
            'def result := throwError "invalid value {sorry}"\n',
            'def result := throwErrorAt ref "invalid value {sorry}"\n',
            'def result := throwNamedError example "named error {sorry}"\n',
            'def result := throwNamedErrorAt ref example "named error {sorry}"\n',
            'def result := logNamedError example "failed {sorry}"\n',
            'def result := logNamedErrorAt ref example "failed {sorry}"\n',
            'def result := logNamedWarning example "warning {sorry}"\n',
            'def result := logNamedWarningAt ref example "warning {sorry}"\n',
            'def result := reportIssue! "issue {sorry}"\n',
            'def result := reportDbgIssue! "debug issue {sorry}"\n',
            'def result := reportEMatchIssue! "matching issue {sorry}"\n',
            'def result := trace_goal[debug] "goal {sorry}"\n',
            'def result := Macro.trace[Macro.scopes] "macro trace {sorry}"\n',
            'def result := trace[Meta.debug] "trace {sorry}"\n',
            'def result := println! "printed {sorry}"\n',
        ):
            with self.subTest(source=source):
                masked, errors = audit_lean.mask_non_code(source)
                self.assertEqual(errors, [])
                self.assertRegex(masked, r"\bsorry\b")

        ordinary, errors = audit_lean.mask_non_code(
            'def message : String := "literal {sorry}"\n'
            'def pair := ("dbg_trace", "literal {sorry}")\n'
        )
        self.assertEqual(errors, [])
        self.assertNotRegex(ordinary, r"\bsorry\b")


    def test_unexpected_extra_dependency_is_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            create_project(root)
            lakefile = (root / "lakefile.toml").read_text(encoding="utf-8")
            lakefile += (
                '\n[[require]]\n'
                'name = "unreviewedDependency"\n'
                'git = "https://example.invalid/unreviewed.git"\n'
                'rev = "0123456789abcdef0123456789abcdef01234567"\n'
            )
            (root / "lakefile.toml").write_text(lakefile, encoding="utf-8")
            report = audit_lean.audit(root)
            self.assertTrue(
                any(item["issue"] == "unexpected extra Lake dependency declarations"
                    for item in report["errors"]),
                report["errors"],
            )


if __name__ == "__main__":
    unittest.main()
