import Gap
import CauchyRule
import Mathlib.Data.Fin.VecNotation
namespace NestedCut.Four.Rect
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


def lengths : Fin 4 → Fin 4 → ℕ :=
  ![![1,3,3,4], ![1,2,3,4], ![0,0,2,4], ![0,0,2,2]]

def example4 : Coloring 4 := fun p => p.2.2.val < lengths p.1 p.2.1

def intEvent (p : SDP.Quad (Fin 4)) : ℤ := oneZero (example4 (SDP.A p)) (example4 (SDP.D p))

lemma count_four : (∑ p, intEvent p) = 97 := by
  simp only [Fintype.sum_prod_type]
  decide +kernel

theorem example_score : 2 * prob (lift (by decide : 0 < 4) example4) = 97/128 := by
  have h : (∑ p, event example4 p) = 97 := by
    change (∑ p, (intEvent p : ℝ)) = 97
    exact_mod_cast count_four
  rw [transfer,h]
  norm_num

theorem counterexample :
    ∃ F : RealRule, BorelRule F ∧
      (∀ p : Tri, F p.1 p.2.1 p.2.2 = true ↔ left3 F p + right3 F p ≤ 1) ∧
      2 * prob F = 3/4 ∧ ¬ Optimal F := by
  refine ⟨linearRule quant,fixed_below.1,fixed_below.2.1,fixed_below.2.2,?_⟩
  intro he
  have h := he _ (lift_borel (by decide : 0 < 4) example4)
  linarith only [h,example_score,fixed_below.2.2]

#print axioms example_score
#print axioms counterexample

end
end NestedCut.Four.Rect
