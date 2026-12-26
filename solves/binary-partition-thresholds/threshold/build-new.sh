#!/bin/sh
# Run after sh build-core.sh. Use "kernel" to stop before compiled evaluation.
set -eu
umask 077
export LEAN_PATH=.
export LEAN_NUM_THREADS=1
check_module() {
    echo "Checking $1"
    lean -j1 -s65536 -o "$1.olean" "$1.lean"
    leanchecker -v "$1"
}
for f in Lift Stream Window Decision Linear Example Maximum Isolation Unique; do
    check_module "$f"
done
lean Check.lean
if [ "${1:-}" = kernel ]; then exit 0; fi
# To accelerate native_decide, optionally precompile its small dependency graph.
# Do this only in a clean working directory with reviewed sources.
if [ "${1:-}" = macos ]; then
    for f in Base Bridge Machine Isolation; do
        lean -j1 -s65536 -o "$f.olean" -c "$f.c" "$f.lean"
    done
    leanc -O2 -DLEAN_EXPORTING -shared -o libIsolation.dylib Base.c Bridge.c Machine.c Isolation.c
    lean --plugin="$PWD/libIsolation.dylib=initialize_Isolation" Audit.lean -o Audit.olean
    leanchecker -v Audit
else
    check_module Audit
fi
check_module Headline
