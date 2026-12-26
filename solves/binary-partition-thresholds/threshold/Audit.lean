import Isolation
namespace AtlasPartitions.Isolation
set_option maxHeartbeats 8000000
set_option maxRecDepth 24000
-- This extra check trusts Lean's evaluation machinery. The general classification
-- and the individual maximum at 137 are separate kernel proofs.
theorem verified : full = true := by native_decide
#print axioms verified
end AtlasPartitions.Isolation
