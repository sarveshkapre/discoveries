#!/bin/sh
# From proofs/ with the pinned dependencies available: lake env sh reproduce.sh
set -eu
cd "$(dirname "$0")"
out=${PAPERS_OUT:-.lake/replay}
mkdir -p "$out"
for file in "$out"/*.olean; do
  if test -f "$file"; then
    echo "Use an empty PAPERS_OUT directory for an independent replay." >&2
    exit 2
  fi
done
export LEAN_PATH="$out:${LEAN_PATH:?Run with lake env}"
mods="A380377 A380383 BalancedElections OddOptimum ElectionSearch ElectionRows EvenList A226912 SquareBand SquareTiling SquareShelves SquareFive SquareContinuum SquareLoss SquareThreshold A094589 QuetBlock QuetPowers QuetExpansion QuetSeries QuetRule QuetJump QuetDegree QuetNewton QuetAccess QuetMeans QuetCascade QuetInterpolation QuetUpper QuetRefine QuetPhase QuetNear QuetLower QuetEnergy QuetWave QuetClock QuetGeometry QuetModulus QuetForcing QuetWeights QuetConcentration QuetTransmission QuetScales QuetFine QuetExtremes QuetResult QuetRate QuetTable QuetCutoff QuetBudget QuetWindow QuetPrecision Applications Audit"
lean --version
echo "Pinned mathlib4 0df444a360eaa60ab8c11dca51a86af692955474"
for m in $mods; do
  echo "Checking $m"
  lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
    -o "$out/$m.olean" "$m.lean"
done
echo "Kernel replay starting from an empty environment, including imported constants"
leanchecker --verbose --fresh Audit
echo "Fresh replay PASS"
echo "Kernel replay of the individual project modules"
for m in $mods; do
  leanchecker --verbose "$m"
done
echo "Individual replay PASS"
