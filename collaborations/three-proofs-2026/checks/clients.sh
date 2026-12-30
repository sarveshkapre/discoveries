#!/bin/sh
# After the main proof, run from proofs/ with "lake env sh ../checks/clients.sh".
set -eu
cd "$(dirname "$0")/../proofs"
out=${PAPERS_OUT:-.lake/replay}
if ! test -s "$out/Audit.olean"; then
  echo "Build the core with sh reproduce.sh in the Lean project environment first." >&2
  exit 2
fi
clients="$out/clients"
if ! mkdir "$clients"; then
  echo "Use a fresh output directory for each run." >&2
  exit 2
fi
export LEAN_PATH="$clients:$out:${LEAN_PATH:?Run with lake env}"

verify () {
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
    -R ../checks -o "$clients/$1.olean" "../checks/$1.lean" || return 1
  leanchecker --verbose "$1"
}
verify Downstream > "$clients/downstream.txt" 2>&1 || { cat "$clients/downstream.txt" >&2; exit 1; }
cat "$clients/downstream.txt"
verify AlmostSquares > "$clients/almost-squares.txt" 2>&1 || { cat "$clients/almost-squares.txt" >&2; exit 1; }
cat "$clients/almost-squares.txt"
if test "${READERS_FRESH:-yes}" = yes; then
  leanchecker --verbose --fresh AlmostSquares >> "$clients/almost-squares.txt" 2>&1 || { cat "$clients/almost-squares.txt" >&2; exit 1; }
  echo 'Fresh replay PASS' >> "$clients/almost-squares.txt"
  echo 'Fresh replay of AlmostSquares passed.'
fi
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --run ../checks/Access.lean > "$clients/lean-access.txt"
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --run ../checks/Votes.lean > "$clients/lean-votes.txt"
cmp "$clients/lean-access.txt" ../logs/lean-access.txt
cmp "$clients/lean-votes.txt" ../logs/lean-votes.txt
echo "All 31 integer results match the archived outputs."
