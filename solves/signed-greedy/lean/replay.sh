#!/bin/bash
# Run from the source directory using a prebuilt mathlib checkout.
set -euo pipefail
cd "$(dirname "$0")"
# Either point M at a pinned mathlib checkout or provide a flat cache
# containing lake-manifest.json and packages/<package>/<module>.olean.
if [[ -n "${FLAT_CACHE:-}" ]]; then
  test -z "${M:-}" || { echo "Set only one cache location." >&2; exit 1; }
  python3 -IB - "$FLAT_CACHE" <<'PY'
from pathlib import Path
import sys,json
root = Path(sys.argv[1])
pkgs = json.loads((root/'lake-manifest.json').read_text())['packages']
recorded = Path('mathlib-revision').read_text().strip()
pins = [m['rev'] for m in pkgs if m['name'] == 'mathlib']
if pins != [recorded] or not (root/'packages/mathlib/Mathlib.olean').is_file():
    raise SystemExit('Expected the pinned mathlib in the compiled cache')
PY
  export LEAN_PATH=.
  for d in "$FLAT_CACHE"/packages/*; do
    if [[ -d "$d" ]]; then export LEAN_PATH="$LEAN_PATH:$d"; fi
  done
else
  : "${M:?Set M to a mathlib checkout with compiled dependencies}"
  test "$(git --no-optional-locks -C "$M" rev-parse HEAD)" = "$(cat mathlib-revision)"
  test -d "$M/.lake/build/lib/lean"
  export LEAN_PATH=".:$M/.lake/build/lib/lean"
  for d in "$M"/.lake/packages/*/.lake/build/lib/lean; do
    if [[ -d "$d" ]]; then export LEAN_PATH="$LEAN_PATH:$d"; fi
  done
fi
lean --version | grep -F 'version 4.33.1,'
modules="Rule Locality Packing Count Growth Bounded Pair Periodic Unit Residue Survival Applications Audit WordDefs WordBridge WordMin Rows Emits RowLaw RowTrace Stages DyadicSize Dyadic Audit611 Six SeedBridge Frame Enter Middle ExitSix Jump Counterexample Audit120 Density AuditDensity Backward Quiet Trials Forward Grid TwoLocal FourHoles LastTwo Balanced Peak AuditMinimum AffineTests ObservedTests Disjunction FirstEighteen MinimumPrefix Recognition Identification AuditInference Cutoffs StageBand DensityInterval AuditInterval Ternary DigitCount DigitGrowth AuditDigits FiveFrame FiveBand FivePrepare FivePhases FiveJump FiveTail FiveReturn FiveFirst FiveSecond FiveInitial FiveClassification FiveGrowth AuditFive QuintFrame QuintSpan QuintTable QuintFacts QuintReject QuintLedger QuintRealize QuintTally QuintPoly QuintCover QuintSymbol QuintData QuintRun QuintFilters QuintSound QuintLengths QuintPair QuintJump QuintParameters QuintStart QuintRestart QuintMain QuintCount QuintRatios QuintMesh QuintBand QuintDensity QuintAudit"
for module in $modules; do
  echo "Compiling $module"
  lean -j1 -s 262144 -DwarningAsError=true -o "$module.olean" "$module.lean" </dev/null
done
for module in $modules; do
  echo "Replaying $module"
  leanchecker -v "$module" </dev/null
done
echo 'All modules compiled and replayed.'
