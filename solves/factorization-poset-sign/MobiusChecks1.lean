import MobiusData

namespace FactorPoset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem verifiedChunk6 : ∀ i : Fin 24, GoodIndex (144+i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem verifiedChunk7 : ∀ i : Fin 24, GoodIndex (168+i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem verifiedChunk8 : ∀ i : Fin 24, GoodIndex (192+i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem verifiedChunk9 : ∀ i : Fin 24, GoodIndex (216+i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem verifiedChunk10 : ∀ i : Fin 24, GoodIndex (240+i.val) := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem verifiedChunk11 : ∀ i : Fin 24, GoodIndex (264+i.val) := by
  decide +kernel

end FactorPoset
