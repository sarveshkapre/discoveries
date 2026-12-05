import MobiusData

namespace FactorPoset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem verifiedChunk24 : ∀ i : Fin 24, GoodIndex (576+i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem verifiedChunk25 : ∀ i : Fin 24, GoodIndex (600+i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem verifiedChunk26 : ∀ i : Fin 24, GoodIndex (624+i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem verifiedChunk27 : ∀ i : Fin 24, GoodIndex (648+i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem verifiedChunk28 : ∀ i : Fin 24, GoodIndex (672+i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem verifiedChunk29 : ∀ i : Fin 24, GoodIndex (696+i.val) := by
  decide +kernel

end FactorPoset
