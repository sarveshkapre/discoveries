#!/bin/bash
# Use a trusted, already-built Mathlib checkout. No dependency updates.
set -euo pipefail
cd "$(dirname "$0")"
: "${M:?Set M to the absolute path to the built Mathlib checkout}"
lean --version | grep -F 'version 4.33.1,'
test "$(git -C "$M" rev-parse HEAD)" = "$(cat mathlib-revision)"
export LEAN_PATH=".:$M/.lake/build/lib/lean"
for d in "$M"/.lake/packages/*/.lake/build/lib/lean; do export LEAN_PATH="$LEAN_PATH:$d"; done
modules=(
  ShannonBase Online PathOnline Linear Packed Cert Tables
  Coverage ArrivalModel History Reports Lower PathLower Pair
  Cases0 Cases1 Cases2 Cases3 Cases4 Cases5
  All Stress WholeCycle Keys Views Unified OneDealer Example Audit
)
test "${#modules[@]}" -eq 29
for module in "${modules[@]}"; do
  echo "Building $module"
  lean -s65536 -j1 -o "$module.olean" "$module.lean"
done
for module in "${modules[@]}"; do
  leanchecker -v "$module"
done
echo 'All 29 modules passed.'

# Optional comparison against the preceding 27-module edition.
if [[ -n "${OLD_PROOF:-}" ]]; then
  export OLD_PROOF
  lean -s65536 -j1 ../checks/Interface.lean
fi
