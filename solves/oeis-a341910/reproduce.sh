#!/bin/sh
# Run from this directory after `lake exe cache get` or with the pinned dependencies cached.
set -eu
lake env sh -eu <<'LEAN'
mkdir -p .lake/replay
export LEAN_PATH=".lake/replay:$LEAN_PATH"
lean --version
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o .lake/replay/RankBallot.olean RankBallot.lean
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o .lake/replay/RankCuts.olean RankCuts.lean
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o .lake/replay/RankSeparation.olean RankSeparation.lean
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o .lake/replay/RankTies.olean RankTies.lean
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o .lake/replay/A341910.olean A341910.lean
lean -DautoImplicit=false -DrelaxedAutoImplicit=false Check.lean
leanchecker --verbose RankBallot
leanchecker --verbose RankCuts
leanchecker --verbose RankSeparation
leanchecker --verbose RankTies
leanchecker --verbose A341910
LEAN
