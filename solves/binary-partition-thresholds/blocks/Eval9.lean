import Tables9
namespace AtlasPartitions.Higher
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
theorem checked512 : pass512 = true := by native_decide
#print axioms checked512
end AtlasPartitions.Higher
