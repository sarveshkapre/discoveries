#!/bin/sh
# The sibling package locks Lean and Mathlib and supplies A075100.lean.
set -eu
cd "$(dirname "$0")/../oeis-a075100"
sh reproduce.sh
lake env sh -eu <<'LEAN'
export LEAN_PATH=".lake/replay:$LEAN_PATH"
src=../oeis-a075100-rigidity
lean -R "$src" -DautoImplicit=false -DrelaxedAutoImplicit=false -o .lake/replay/Rigidity.olean "$src/Rigidity.lean"
lean -R "$src" -DautoImplicit=false -DrelaxedAutoImplicit=false "$src/CheckRigidity.lean"
leanchecker --verbose Rigidity
LEAN
python3 -IB ../oeis-a075100-rigidity/check_rigidity.py
