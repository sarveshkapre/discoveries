#!/bin/sh
# Run in a clean copy. Lean 4.33.1, with only the standard library.
# macos selects precompiled Lean definitions for the three finite audits.
set -eu
umask 077
export LEAN_PATH=.
export LEAN_NUM_THREADS=1
mode=${1:-plain}
module() {
    echo "Checking $1"
    lean -j1 -s65536 -o "$1.olean" -c "$1.c" "$1.lean"
    leanchecker -v "$1"
}
for f in Base Bridge Machine Lift Stream Sharp Lift2 Stability Corollaries; do module "$f"; done
if [ "$mode" = kernel ]; then exit 0; fi
for f in Graph Patterns Transition Tables Tables6 Forms9 Tables9; do module "$f"; done
audit() {
    target=$1
    name=$2
    shift 2
    if [ "$mode" = macos ]; then
      leanc -O3 -DLEAN_EXPORTING -shared -o "lib$name.dylib" Base.c Bridge.c Machine.c Graph.c "$@"
      lean --plugin="$PWD/lib$name.dylib=initialize_$name" -s65536 -o "$target.olean" "$target.lean"
      leanchecker -v "$target"
    else
      module "$target"
    fi
}
audit Eval6 Tables6 Tables6.c
audit Eval Tables Tables.c
audit Eval9 Tables9 Tables.c Forms9.c Tables9.c
for f in Proof Closed Next Exact; do module "$f"; done
echo 'All proof modules checked and replayed.'
