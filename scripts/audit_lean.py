#!/usr/bin/env python3
"""Static source audit for AI-New; this is not a Lean proof checker."""
from __future__ import annotations

import argparse
import json
import re
import sys
import tomllib
from pathlib import Path


EXPECTED_TOOLCHAIN = "leanprover/lean4:v4.33.0"
EXPECTED_MATHLIB_GIT = "https://github.com/leanprover-community/mathlib4.git"
EXPECTED_MATHLIB_REVISION = "db584cd6d46c92f209a44c0f1c829460d327499d"

FORBIDDEN = (
    (re.compile(r"\\bsorry\\b"), "sorry tactic/token"),
    (re.compile(r"\\bsorryAx\\b"), "direct sorryAx reference"),
    (re.compile(r"\\badmit\\b"), "admit tactic/token"),
    (re.compile(r"(?m)^\\s*(?:(?:private|protected|noncomputable)\\s+)*axiom\\b"), "axiom declaration"),
    (re.compile(r"\\bunsafe\\s+(?:def|theorem|instance|abbrev|opaque)\\b"), "unsafe declaration"),
    (re.compile(r"\\bpartial\\s+(?:def|fixpoint)\\b"), "partial definition"),
    (re.compile(r"\\bopaque\\s+[A-Za-z_][A-Za-z0-9_'.]*"), "opaque declaration"),
)


def mask_non_code(source: str) -> tuple[str, list[str]]:
    """Mask nested comments and strings while preserving offsets and line numbers."""
    chars = list(source)
    errors: list[str] = []
    i = 0
    depth = 0
    in_string = False

    def blank(index: int) -> None:
        if chars[index] != "\\n":
            chars[index] = " "

    while i < len(source):
        if depth:
            if source.startswith("/-", i):
                blank(i)
                blank(i + 1)
                depth += 1
                i += 2
            elif source.startswith("-/", i):
                blank(i)
                blank(i + 1)
                depth -= 1
                i += 2
            else:
                blank(i)
                i += 1
            continue

        if in_string:
            if source[i] == "\\\\":
                blank(i)
                if i + 1 < len(source):
                    blank(i + 1)
                i += 2
            elif source[i] == '"':
                blank(i)
                in_string = False
                i += 1
            else:
                blank(i)
                i += 1
            continue

        if source.startswith("--", i):
            while i < len(source) and source[i] != "\\n":
                blank(i)
                i += 1
        elif source.startswith("/-", i):
            blank(i)
            blank(i + 1)
            depth = 1
            i += 2
        elif source[i] == '"':
            blank(i)
            in_string = True
            i += 1
        else:
            i += 1

    if depth:
        errors.append("unterminated block comment")
    if in_string:
        errors.append("unterminated string literal")
    return "".join(chars), errors


def module_name(path: Path, root: Path) -> str:
    relative = path.relative_to(root).as_posix()
    if relative == "AINew.lean":
        return "AINew"
    return relative[:-5].replace("/", ".")


def line_of(text: str, offset: int) -> int:
    return text.count("\\n", 0, offset) + 1


def audit(root: Path) -> dict:
    errors: list[dict] = []
    root = root.resolve()

    required = (root / "lean-toolchain", root / "lakefile.toml", root / "AINew.lean")
    for path in required:
        if not path.is_file():
            errors.append({"path": str(path.relative_to(root)), "issue": "required project file missing"})

    toolchain_path = root / "lean-toolchain"
    lakefile_path = root / "lakefile.toml"
    toolchain = toolchain_path.read_text(encoding="utf-8").strip() if toolchain_path.is_file() else None
    if toolchain != EXPECTED_TOOLCHAIN:
        errors.append({
            "path": "lean-toolchain",
            "issue": "toolchain does not match the project's pinned Lean release",
            "expected": EXPECTED_TOOLCHAIN,
            "value": toolchain,
        })

    lakefile = lakefile_path.read_text(encoding="utf-8") if lakefile_path.is_file() else ""
    try:
        lake_config = tomllib.loads(lakefile)
    except tomllib.TOMLDecodeError as exc:
        lake_config = {}
        errors.append({
            "path": "lakefile.toml",
            "issue": "invalid TOML",
            "detail": str(exc),
        })

    default_targets = lake_config.get("defaultTargets")
    if not isinstance(default_targets, list) or "AINew" not in default_targets:
        errors.append({
            "path": "lakefile.toml",
            "issue": "default target AINew is not declared in parsed TOML",
        })

    requirements = lake_config.get("require", [])
    mathlib_requirements = [
        item for item in requirements
        if isinstance(item, dict) and item.get("name") == "mathlib"
    ] if isinstance(requirements, list) else []
    if len(mathlib_requirements) != 1:
        errors.append({
            "path": "lakefile.toml",
            "issue": "exactly one Mathlib dependency declaration is required",
            "found": len(mathlib_requirements),
        })
    else:
        mathlib = mathlib_requirements[0]
        if mathlib.get("git") != EXPECTED_MATHLIB_GIT:
            errors.append({
                "path": "lakefile.toml",
                "issue": "Mathlib git URL does not match the approved upstream",
                "expected": EXPECTED_MATHLIB_GIT,
                "value": mathlib.get("git"),
            })
        if mathlib.get("rev") != EXPECTED_MATHLIB_REVISION:
            errors.append({
                "path": "lakefile.toml",
                "issue": "Mathlib revision does not match the project's exact pin",
                "expected": EXPECTED_MATHLIB_REVISION,
                "value": mathlib.get("rev"),
            })

    lean_libraries = lake_config.get("lean_lib", [])
    if not isinstance(lean_libraries, list) or not any(
        isinstance(item, dict) and item.get("name") == "AINew"
        for item in lean_libraries
    ):
        errors.append({
            "path": "lakefile.toml",
            "issue": "AINew lean_lib target is not declared in parsed TOML",
        })

    excluded = {".git", ".lake", ".venv", "build", "dist", "__pycache__"}
    lean_files = sorted(
        path for path in root.rglob("*.lean")
        if not any(part in excluded for part in path.relative_to(root).parts)
    )
    modules: dict[str, Path] = {}
    imports_by_module: dict[str, list[str]] = {}

    for path in lean_files:
        module = module_name(path, root)
        if module in modules:
            errors.append({"path": str(path.relative_to(root)), "issue": "duplicate module path", "module": module})
            continue
        modules[module] = path

        original = path.read_text(encoding="utf-8")
        masked, lexical_errors = mask_non_code(original)
        for issue in lexical_errors:
            errors.append({"path": str(path.relative_to(root)), "issue": issue})

        for pattern, description in FORBIDDEN:
            for match in pattern.finditer(masked):
                errors.append({
                    "path": str(path.relative_to(root)),
                    "line": line_of(masked, match.start()),
                    "issue": description,
                    "token": match.group(0).strip(),
                })

        imports: list[str] = []
        for line in masked.splitlines():
            match = re.match(r"^\\s*(?:public\\s+)?import\\s+(.+?)\\s*$", line)
            if match:
                imports.extend(match.group(1).split())
        imports_by_module[module] = imports

    for module, imports in imports_by_module.items():
        for imported in imports:
            if imported == "AINew" or imported.startswith("AINew."):
                if imported not in modules:
                    errors.append({
                        "path": str(modules[module].relative_to(root)),
                        "issue": "unresolved project import",
                        "import": imported,
                    })

    reachable: set[str] = set()
    pending = ["AINew"] if "AINew" in modules else []
    while pending:
        current = pending.pop()
        if current in reachable:
            continue
        reachable.add(current)
        for imported in imports_by_module.get(current, []):
            if (imported == "AINew" or imported.startswith("AINew.")) and imported in modules:
                if imported not in reachable:
                    pending.append(imported)

    for module in sorted(set(modules) - reachable):
        errors.append({
            "path": str(modules[module].relative_to(root)),
            "issue": "Lean source is not reachable from AINew default target",
            "module": module,
        })

    return {
        "result": "PASS" if not errors else "FAIL",
        "scope": "static source hygiene and import closure; not Lean elaboration or kernel verification",
        "root": str(root),
        "lean_toolchain": toolchain,
        "pinned_git_revisions": [
            item.get("rev") for item in mathlib_requirements
            if isinstance(item.get("rev"), str)
        ],
        "lean_files": len(lean_files),
        "modules_reachable_from_default_target": len(reachable),
        "errors": errors,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parents[1], help="AI-New repository root")
    parser.add_argument("--json", action="store_true", help="emit machine-readable JSON")
    args = parser.parse_args()
    report = audit(args.root)

    if args.json:
        print(json.dumps(report, ensure_ascii=False, indent=2))
    else:
        print(f"Lean source audit: {report['result']}")
        print(f"Toolchain: {report['lean_toolchain'] or 'MISSING'}")
        print(f"Pinned git revisions: {', '.join(report['pinned_git_revisions']) or 'MISSING'}")
        print(f"Lean modules: {report['modules_reachable_from_default_target']}/{report['lean_files']} reachable")
        print(f"Scope: {report['scope']}")
        for item in report["errors"]:
            location = item.get("path", "?") + (f":{item['line']}" if "line" in item else "")
            print(f"ERROR {location}: {item['issue']}")

    return 0 if report["result"] == "PASS" else 1


if __name__ == "__main__":
    sys.exit(main())
