#!/bin/sh
# Run from this directory after `lake exe cache get` or with the pinned dependencies cached.
set -eu
lake env sh -eu <<'LEAN'
mkdir -p .lake/replay
export LEAN_PATH=".lake/replay:$LEAN_PATH"
lean --version
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o .lake/replay/A141204.olean A141204.lean
lean -DautoImplicit=false -DrelaxedAutoImplicit=false Check.lean
leanchecker --verbose A141204
LEAN
