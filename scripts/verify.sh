#!/bin/sh
set -eu

ROOT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
cd "$ROOT_DIR"

# Capture repository identity before creating an optional in-repository log file.
GIT_AVAILABLE=0
GIT_BRANCH=""
GIT_HEAD=""
GIT_STATUS=""
if command -v git >/dev/null 2>&1 && git rev-parse --show-toplevel >/dev/null 2>&1; then
  GIT_AVAILABLE=1
  GIT_BRANCH=$(git branch --show-current)
  GIT_HEAD=$(git rev-parse HEAD)
  GIT_STATUS=$(git status --porcelain)
fi

# Optional durable log. All output is replayed to the caller when this script exits.
LOG_FILE=${VERIFY_LOG_FILE:-}
if [ -n "$LOG_FILE" ]; then
  case "$LOG_FILE" in
    /*) ;;
    *) LOG_FILE="$ROOT_DIR/$LOG_FILE" ;;
  esac
  mkdir -p "$(dirname "$LOG_FILE")"
  exec 3>&1
  exec >"$LOG_FILE" 2>&1
  trap 'status=$?; trap - 0; exec 1>&3 2>&1; cat "$LOG_FILE" >&3; exit "$status"' 0
fi

printf '%s\n' "== Verification environment"
printf 'UTC timestamp: '
date -u '+%Y-%m-%dT%H:%M:%SZ'
printf 'Repository root: %s\n' "$ROOT_DIR"
printf 'Lean toolchain pin: '
if [ -f lean-toolchain ]; then
  cat lean-toolchain
else
  printf '%s\n' "MISSING"
fi
if command -v uname >/dev/null 2>&1; then
  printf 'Platform: '
  uname -srmo
fi
if [ "$GIT_AVAILABLE" -eq 1 ]; then
  printf 'Git branch: %s\n' "$GIT_BRANCH"
  printf 'Git HEAD: %s\n' "$GIT_HEAD"
  if [ -n "$GIT_STATUS" ]; then
    printf '%s\n' "Git working tree at start: DIRTY"
    printf '%s\n' "$GIT_STATUS"
  else
    printf '%s\n' "Git working tree at start: CLEAN"
  fi
else
  printf '%s\n' "Git metadata: unavailable"
fi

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
printf 'Python: %s\n' "$(python3 --version 2>&1)"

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
