-- Nine-vertex specialization of the search credited in NineEngine.lean.
import NineFaces
import NineHigh
import NineOne
import NineZero

namespace PEqualNP.Outside.NineVertex
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem lower : Imp [] 0 15 :=
  imp_run [[2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14], [1], [0]] allSubs (by decide +kernel) (ctc pieceHigh (ctc pieceOne (ctc pieceZero ctn)))

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

/-- Vertex 4 is an unused input. -/
theorem nineLower (D : Circuit) (hD : FanInTwo D)
    (hf : ∀ y : Fin 10 → Bool, D.eval (List.ofFn y) = f y) : 15 ≤ D.size := by
  by_contra! h
  exact lower _ h (bridge D hD hf)

#print axioms nineLower

end PEqualNP.Outside.NineVertex
