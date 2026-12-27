#!/bin/sh
set -eu

ROOT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
cd "$ROOT_DIR"

if ! command -v python3 >/dev/null 2>&1; then
  printf '%s\n' "ERROR: python3 is required for the static source audit." >&2
  exit 127
fi

PYTHON_VERSION=$(python3 -c 'import sys; print("%d.%d" % sys.version_info[:2])')
PYTHON_MAJOR=${PYTHON_VERSION%%.*}
PYTHON_MINOR=${PYTHON_VERSION#*.}
if [ "$PYTHON_MAJOR" -lt 3 ] || { [ "$PYTHON_MAJOR" -eq 3 ] && [ "$PYTHON_MINOR" -lt 11 ]; }; then
  printf '%s\n' "ERROR: Python 3.11 or newer is required (tomllib is part of the standard library)." >&2
  exit 2
fi

printf '%s\n' "== Static audit unit tests"
python3 -m unittest discover -s scripts/tests -p "test_*.py" -v

printf '%s\n' "== Static Lean source audit"
python3 scripts/audit_lean.py

if ! command -v lake >/dev/null 2>&1; then
  printf '%s\n' "ERROR: Lake is not installed. Install elan and the pinned Lean toolchain first." >&2
  exit 127
fi
if ! command -v lean >/dev/null 2>&1; then
  printf '%s\n' "ERROR: Lean is not installed or is not available on PATH." >&2
  exit 127
fi

printf '%s\n' "== Lean toolchain"
LEAN_VERSION=$(lean --version)
printf '%s\n' "$LEAN_VERSION"
case "$LEAN_VERSION" in
  *"version 4.33.0"*) ;;
  *)
    printf '%s\n' "ERROR: expected Lean 4.33.0 from lean-toolchain." >&2
    exit 2
    ;;
esac
lake --version

printf '%s\n' "== Resolve pinned Mathlib and retrieve its build cache"
lake exe cache get

printf '%s\n' "== Build all declared AI-New modules"
lake build

printf '%s\n' "Verification command completed. Static checks and build passed; this is not the independent proof audit."
