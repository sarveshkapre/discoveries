#!/bin/sh
# Run after the reduction or full build to replay the compiler-independent modules.
set -eu
lake env sh -eu <<'BUILD'
export LEAN_PATH=".lake/replay:$LEAN_PATH"
for module in Blocks OMAStatements.S_oeis_a218976_c2 Arithmetic Greedy Soundness Reduction
do
    leanchecker --verbose "$module"
done
BUILD
