module
-- Module-system adaptation of the pinned PEqualNP development. See README for provenance.

public import PEqualNP.ThreeGateGain.FiniteFrame

@[expose] public section

namespace GainFinite
set_option maxHeartbeats 0
set_option maxRecDepth 200000

theorem census03 : checkHost 3 = true := by decide +kernel

end GainFinite
