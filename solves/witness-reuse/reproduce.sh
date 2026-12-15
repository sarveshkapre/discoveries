#!/bin/sh
# Offline Lean build with pinned Mathlib dependencies already on LEAN_PATH.
set -eu
: "${LEAN_PATH:?Set LEAN_PATH with the pinned Mathlib and its built dependencies}"
export LEAN_PATH=".:${LEAN_PATH}"
case "$(uname -s)" in
    Darwin) ext=dylib ;;
    Linux) ext=so ;;
    *) echo "Use direct Lean commands for your platform." >&2; exit 2 ;;
esac
build_module() {
    lean -DautoImplicit=false -o "$1.olean" "$1.lean"
}
build_source() {
    lean -DautoImplicit=false -o "$1.olean" -c "$1.c" "$1.lean"
}
check_tree() {
    lean -DautoImplicit=false -j6 --plugin="$PWD/lib$1.$ext=initialize_$1" -o "$2.olean" "$2.lean"
}
for m in Chord Unique; do build_module "$m"; done
build_source Census
leanc -O3 -DLEAN_EXPORTING -shared -o "libCensus.$ext" Census.c
for m in Cut Sound RiseHeights Walk; do build_module "$m"; done
check_tree Census Checked
build_module Limits
build_source Gate
leanc -O3 -DLEAN_EXPORTING -shared -o "libGate.$ext" Gate.c
for m in Ledger Pending Proof Window Critical Overlap; do build_module "$m"; done
check_tree Gate Complete
build_module Results
build_module Crossing
build_module Corollary
build_source Sweep
leanc -O3 -DLEAN_EXPORTING -shared -o "libSweep.$ext" Gate.c Sweep.c
for m in Shapes Forced LastBlock Forward Converse Slope; do build_module "$m"; done
check_tree Sweep Exhaustion
for m in Endpoint Nineteen; do build_module "$m"; done
build_source ReuseTree
leanc -O3 -DLEAN_EXPORTING -shared -o "libReuseTree.$ext" ReuseTree.c
check_tree ReuseTree ReuseCheck
for m in ReuseCut ReuseProof Echo Debts Cover SourceBound ASummary FortySeven Example72; do
    build_module "$m"
done
build_source Ahead
leanc -O3 -DLEAN_EXPORTING -shared -o "libAhead.$ext" ReuseTree.c Ahead.c
check_tree Ahead Tenth
for m in Bridge FourSources Result Size AuditFinal; do build_module "$m"; done
leanchecker -v Chord Unique Census Cut Sound RiseHeights Walk Checked Limits \
    Gate Ledger Pending Proof Window Critical Overlap Complete Results Crossing Corollary \
    Sweep Shapes Forced LastBlock Forward Converse Slope Exhaustion Endpoint Nineteen \
    ReuseTree ReuseCut ReuseProof ReuseCheck Echo Debts Cover SourceBound ASummary \
    FortySeven Example72 Ahead Tenth Bridge FourSources Result Size AuditFinal
