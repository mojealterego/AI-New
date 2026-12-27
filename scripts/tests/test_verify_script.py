from __future__ import annotations

import os
import shutil
import subprocess
import tempfile
import unittest
from pathlib import Path


REPO_ROOT = Path(__file__).resolve().parents[2]
VERIFY_SCRIPT = REPO_ROOT / "scripts" / "verify.sh"
AUDIT_SCRIPT = REPO_ROOT / "scripts" / "audit_lean.py"
AUDIT_TESTS = REPO_ROOT / "scripts" / "tests" / "test_audit_lean.py"


def create_fixture(root: Path) -> None:
    scripts = root / "scripts"
    tests = scripts / "tests"
    (root / "AINew").mkdir(parents=True)
    tests.mkdir(parents=True)

    shutil.copy2(VERIFY_SCRIPT, scripts / "verify.sh")
    shutil.copy2(AUDIT_SCRIPT, scripts / "audit_lean.py")
    shutil.copy2(AUDIT_TESTS, tests / "test_audit_lean.py")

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


def create_fake_tools(
    root: Path,
    *,
    lean_version: str = "Lean (version 4.33.0, release)",
    lake_build_exit: int = 0,
    include_lake: bool = True,
) -> tuple[Path, Path]:
    fake_bin = root / "fake-bin"
    fake_bin.mkdir()
    python_path = shutil.which("python3")
    if python_path is None:
        raise RuntimeError("python3 is required for verification-script tests")
    (fake_bin / "python3").symlink_to(python_path)

    (fake_bin / "lean").write_text(
        '#!/bin/sh\n'
        'if [ "$1" = "--version" ]; then\n'
        f'  printf "%s\\\\n" "{lean_version}"\n'
        '  exit 0\n'
        'fi\n'
        'exit 90\n',
        encoding="utf-8",
    )
    (fake_bin / "lean").chmod(0o755)

    calls_file = root / "lake-calls.txt"
    if include_lake:
        (fake_bin / "lake").write_text(
            '#!/bin/sh\n'
            'printf "%s\\\\n" "$*" >> "$MOCK_LAKE_CALLS"\n'
            'if [ "$1" = "--version" ]; then printf "%s\\\\n" "Lake mock"; exit 0; fi\n'
            'if [ "$1" = "exe" ] && [ "$2" = "cache" ] && [ "$3" = "get" ]; then exit 0; fi\n'
            f'if [ "$1" = "build" ]; then exit {lake_build_exit}; fi\n'
            'exit 91\n',
            encoding="utf-8",
        )
        (fake_bin / "lake").chmod(0o755)
    return fake_bin, calls_file



def initialize_git_repository(root: Path) -> None:
    git = shutil.which("git")
    if git is None:
        raise RuntimeError("git is required for verification metadata integration tests")
    subprocess.run(
        [git, "init", "--initial-branch=main"],
        cwd=root,
        check=True,
        capture_output=True,
        text=True,
    )
    subprocess.run([git, "config", "user.name", "AI-New Verification Test"], cwd=root, check=True)
    subprocess.run([git, "config", "user.email", "verification-test@example.invalid"], cwd=root, check=True)
    subprocess.run([git, "add", "."], cwd=root, check=True)
    subprocess.run(
        [git, "commit", "-m", "Create reproducibility test fixture"],
        cwd=root,
        check=True,
        capture_output=True,
        text=True,
    )


class VerifyScriptIntegrationTests(unittest.TestCase):
    def run_verify(
        self,
        root: Path,
        fake_bin: Path,
        calls_file: Path,
        *,
        log_path: str = "artifacts/verify.log",
    ) -> subprocess.CompletedProcess[str]:
        env = os.environ.copy()
        env["PATH"] = str(fake_bin) + os.pathsep + os.defpath
        env["VERIFY_LOG_FILE"] = log_path
        env["MOCK_LAKE_CALLS"] = str(calls_file)
        return subprocess.run(
            ["sh", str(root / "scripts" / "verify.sh")],
            cwd=root,
            env=env,
            text=True,
            capture_output=True,
            timeout=60,
            check=False,
        )

    def test_mock_toolchain_success_writes_reproducibility_log(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            create_fixture(root)
            fake_bin, calls_file = create_fake_tools(root)
            initialize_git_repository(root)
            result = self.run_verify(root, fake_bin, calls_file)

            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn("Git branch: main", result.stdout)
            self.assertIn("Git working tree at start: CLEAN", result.stdout)
            log = root / "artifacts" / "verify.log"
            self.assertTrue(log.is_file())
            contents = log.read_text(encoding="utf-8")
            self.assertIn("UTC timestamp:", contents)
            self.assertIn("Lean toolchain pin: leanprover/lean4:v4.33.0", contents)
            self.assertIn("20 tests", contents)
            self.assertIn("Verification command completed", contents)
            calls = calls_file.read_text(encoding="utf-8").splitlines()
            self.assertEqual(calls, ["--version", "exe cache get", "build"])
            self.assertIn("Verification command completed", result.stdout)

    def test_wrong_lean_version_stops_before_lake(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            create_fixture(root)
            fake_bin, calls_file = create_fake_tools(
                root, lean_version="Lean (version 4.32.0, release)"
            )
            result = self.run_verify(root, fake_bin, calls_file)

            self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
            self.assertIn("expected Lean 4.33.0", result.stdout)
            self.assertFalse(calls_file.exists())

    def test_missing_lake_returns_127_and_keeps_log(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            create_fixture(root)
            fake_bin, calls_file = create_fake_tools(root, include_lake=False)
            result = self.run_verify(root, fake_bin, calls_file)

            self.assertEqual(result.returncode, 127, result.stdout + result.stderr)
            self.assertIn("Lake is not installed", result.stdout)
            self.assertTrue((root / "artifacts" / "verify.log").is_file())
            self.assertFalse(calls_file.exists())

    def test_lake_build_exit_code_is_propagated(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            create_fixture(root)
            fake_bin, calls_file = create_fake_tools(root, lake_build_exit=7)
            result = self.run_verify(root, fake_bin, calls_file)

            self.assertEqual(result.returncode, 7, result.stdout + result.stderr)
            self.assertIn("== Build all declared AI-New modules", result.stdout)
            calls = calls_file.read_text(encoding="utf-8").splitlines()
            self.assertEqual(calls, ["--version", "exe cache get", "build"])


    def test_missing_lean_returns_127_before_lake_calls(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            create_fixture(root)
            fake_bin, calls_file = create_fake_tools(root)
            (fake_bin / "lean").unlink()
            result = self.run_verify(root, fake_bin, calls_file)

            self.assertEqual(result.returncode, 127, result.stdout + result.stderr)
            self.assertIn("Lean is not installed", result.stdout)
            self.assertFalse(calls_file.exists())


if __name__ == "__main__":
    unittest.main()
