import MobiusData

namespace FactorPoset

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem verifiedChunk72 : ∀ i : Fin 24, GoodIndex (1728+i.val) := by
  decide +kernel

end FactorPoset
