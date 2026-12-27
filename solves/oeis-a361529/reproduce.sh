#!/bin/sh
# Run from this directory after `lake exe cache get` or with the pinned dependencies cached.
set -eu
lake env sh -eu <<'LEAN'
mkdir -p .lake/replay
export LEAN_PATH=".lake/replay:$LEAN_PATH"
lean --version
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o .lake/replay/A361529.olean A361529.lean
lean -DautoImplicit=false -DrelaxedAutoImplicit=false Check.lean
leanchecker --verbose A361529
LEAN
