#!/bin/sh
set -eu

ROOT_DIR=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
cd "$ROOT_DIR"

if ! command -v lake >/dev/null 2>&1; then
  printf '%s\n' "ERROR: Lake is not installed. Install elan and the pinned Lean toolchain first." >&2
  exit 127
fi

printf '%s\n' "== Lean toolchain"
lean --version
lake --version

printf '%s\n' "== Build all declared AI-New modules"
lake build

printf '%s\n' "Verification command completed. This is a build check, not the full proof audit."
