import MobiusData

namespace FactorPoset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem verifiedChunk0 : ∀ i : Fin 24, GoodIndex (0+i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem verifiedChunk1 : ∀ i : Fin 24, GoodIndex (24+i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem verifiedChunk2 : ∀ i : Fin 24, GoodIndex (48+i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem verifiedChunk3 : ∀ i : Fin 24, GoodIndex (72+i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem verifiedChunk4 : ∀ i : Fin 24, GoodIndex (96+i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem verifiedChunk5 : ∀ i : Fin 24, GoodIndex (120+i.val) := by
  decide +kernel

end FactorPoset
