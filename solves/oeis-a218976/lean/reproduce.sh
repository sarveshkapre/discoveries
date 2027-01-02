#!/bin/sh
# Run from this directory, after fetching the pinned Mathlib cache.
set -eu
mode=${1:-full}
case "$mode" in
    full|reduction) ;;
    *) echo 'usage: sh reproduce.sh [full|reduction]' >&2; exit 2 ;;
esac
export mode
lake env sh -eu <<'BUILD'
out=.lake/replay
mkdir -p "$out/OMAStatements"
export LEAN_PATH="$out:$LEAN_PATH"
lean --version
check_module() {
    echo "Checking $1"
    lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$out/$1.olean" "$1.lean"
}
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$out/Blocks.olean" -c "$out/Blocks.c" Blocks.lean
check_module OMAStatements/S_oeis_a218976_c2
check_module Arithmetic
check_module Soundness
check_module Greedy
check_module Reduction
if [ "$mode" = reduction ]; then
    echo 'Reduction checked. The Boolean equality for the finite interval is still an assumption.'
    exit 0
fi
# This is the same pure Lean checker, compiled locally to speed up native_decide.
case "$(uname -s)" in
    Darwin) ext=dylib ;;
    Linux) ext=so ;;
    *) echo 'This build script supports macOS and Linux.' >&2; exit 2 ;;
esac
lib="$out/libBlocks.$ext"
leanc -O3 -DLEAN_EXPORTING -shared -o "$lib" "$out/Blocks.c"
echo 'Checking the finite interval by native evaluation. This can take several minutes.'
lean --plugin="$lib=initialize_Blocks" -o "$out/FiniteCheck.olean" FiniteCheck.lean
check_module Result
BUILD
