import Tables
namespace AtlasPartitions.Higher
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
theorem checked128 : pass128 = true := by native_decide
#print axioms checked128
theorem checked256 : pass256 = true := by native_decide
#print axioms checked256
end AtlasPartitions.Higher
