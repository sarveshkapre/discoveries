#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
: "${MATHLIB_ROOT:?Set MATHLIB_ROOT to a compiled mathlib checkout}"
lean_bin="${LEAN_BIN:-lean}"
base="$PWD/../.."
lake="$MATHLIB_ROOT/.lake"
mkdir -p .build
build=$(mktemp -d "$PWD/.build/replay.XXXXXXXX")
deps=$(find "$lake/packages" -type d -path '*/.lake/build/lib/lean' | paste -sd: -)
export LEAN_PATH="$build:$lake/build/lib/lean:$deps"
echo "Clean build in $build"
"$lean_bin" --version
check() {
    for module in "$@"; do
        echo "Checking $module"
        "$lean_bin" -j2 -DautoImplicit=false -o "$build/$module.olean" "$module.lean"
    done
}
(
    cd "$base/a369818"
    check SignedRadix CanonicalDigits MultisetBridge PrefixFour GreedyPrefix
)
(
    cd "$base/greedy-bh-quasipolynomial"
    check SemilinearFunction BoundedCarries PolynomialAtoms Digits BoundedPresburger \
        QuasipolynomialFromFormula GreedyBounds GreedyCollision GreedySearchFormula Progressions
)
check Multiplicity Packing Expressions GeneralSearch BoundedStep GeneralTheorem GeneralDegree
check BagBridge Literal
