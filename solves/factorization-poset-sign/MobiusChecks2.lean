import MobiusData

namespace FactorPoset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem verifiedChunk12 : ∀ i : Fin 24, GoodIndex (288+i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem verifiedChunk13 : ∀ i : Fin 24, GoodIndex (312+i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem verifiedChunk14 : ∀ i : Fin 24, GoodIndex (336+i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem verifiedChunk15 : ∀ i : Fin 24, GoodIndex (360+i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem verifiedChunk16 : ∀ i : Fin 24, GoodIndex (384+i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem verifiedChunk17 : ∀ i : Fin 24, GoodIndex (408+i.val) := by
  decide +kernel

end FactorPoset
