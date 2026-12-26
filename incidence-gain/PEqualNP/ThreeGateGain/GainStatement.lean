module
-- Module-system adaptation of the pinned PEqualNP development. See README for provenance.

public import PEqualNP.ThreeGateGain.GainGeometry
public import PEqualNP.ThreeGateGain.FiniteValue

@[expose] public section

namespace GainStatement
open GainFinite GainGeometry TriangleOptimality Finset
open scoped Classical

/-- The externally recorded statement scores each yes answer directly. -/
theorem score_direct {P L : Type*} [Fintype P] [Fintype L]
    (G : P → L → Prop) (prediction : P → L → Bool) :
    score G (fun p l => prediction p l = true) univ univ =
      (univ.sum fun p : P => univ.sum fun l : L =>
        if prediction p l then @ite ℤ (G p l) (Classical.propDecidable _) 1 (-1) else 0) := by
  classical
  apply sum_congr rfl
  intro p _
  apply sum_congr rfl
  intro l _
  by_cases a : prediction p l = true <;> by_cases b : G p l <;>
    simp [weight,signedCell,hit,a,b]

end GainStatement
