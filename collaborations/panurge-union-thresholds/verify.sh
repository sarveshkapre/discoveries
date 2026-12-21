#!/bin/sh
# Run from this directory with the pinned Mathlib build on LEAN_PATH.
set -eu
: "${LEAN_PATH:?Set LEAN_PATH to your compiled Mathlib and dependency directories}"
export LEAN_PATH=".:$LEAN_PATH"
lean --version
for mod in Six Columns Closure Generators Sharp Upper Exact Layers Powers Local Count Holes Round Rounding Light Density Core Gather Finish Theorem Statement; do
  echo "Building $mod"
  lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
  echo "Replaying $mod"
  leanchecker -v "$mod"
done
echo 'All modules replayed.'
