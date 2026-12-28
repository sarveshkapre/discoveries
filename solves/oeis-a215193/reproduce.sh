#!/bin/sh
# Run from this directory after `lake exe cache get` or with the pinned dependencies cached.
set -eu
lake env sh -eu <<'LEAN'
mkdir -p .lake/replay
export LEAN_PATH=".lake/replay:$LEAN_PATH"
lean --version
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o .lake/replay/FaceSweep.olean FaceSweep.lean
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o .lake/replay/WordBox.olean WordBox.lean
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o .lake/replay/FaceCertificate.olean FaceCertificate.lean
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o .lake/replay/FaceTables.olean FaceTables.lean
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o .lake/replay/A215193.olean A215193.lean
lean -DautoImplicit=false -DrelaxedAutoImplicit=false Check.lean
leanchecker --verbose FaceSweep
leanchecker --verbose WordBox
leanchecker --verbose FaceCertificate
leanchecker --verbose FaceTables
leanchecker --verbose A215193
LEAN
