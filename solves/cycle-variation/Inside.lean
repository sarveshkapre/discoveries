import Strips
namespace NestedCut.Four.Rect
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


lemma zones {a b : ℝ} (hb : 0.064 ≤ b) :
    Disjoint (side b) (leg a) ∧ Disjoint (side b ∪ leg a) core := by
  constructor
  · apply Set.disjoint_left.mpr
    rintro ⟨x,y⟩ h1 h2
    simp only [side,leg,box,mem_prod,mem_Ioo] at h1 h2
    linarith
  · apply Set.disjoint_left.mpr
    rintro ⟨x,y⟩ h1 h2
    simp only [side,leg,box,core,mem_union,mem_prod,mem_Ioo] at h1 h2
    rcases h1 with h|h <;> linarith

namespace Cover
variable {p : Profile} {f : Pt → ℝ} (hf : Cover p f)

include hf

lemma sum_bound :
    (∫ z in side p.left, f z ∂pairLaw) + (∫ z in leg p.right, f z ∂pairLaw) +
    (∫ z in core, f z ∂pairLaw) ≤ ∫ z, f z ∂pairLaw := by
  have hd := zones (a:=p.right) (b:=p.left) (clamp_range _).1
  rw [← setIntegral_union hd.1 (boxM _ _ _ _) hf.int.integrableOn hf.int.integrableOn,
    ← setIntegral_union hd.2 (boxM _ _ _ _) hf.int.integrableOn hf.int.integrableOn]
  exact hf.subset_cost _

lemma center (he : small f) :
    (0.064-0.038)*(0.064-0.038) *
      (0.0475 * (p.left + p.right - 1 + 0.462*0.4142) - 0.02375^2)
        ≤ ∫ z in core, f z ∂pairLaw := by
  apply hf.on_box (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  intro x y ha hb hc hd
  refine ⟨⟨by dsimp; linarith,by dsimp; linarith,
    .inr (.inr (.inr (.inr ⟨by dsimp; linarith,by dsimp; linarith⟩)))⟩,?_⟩
  have h1 := (hf.right_le he).trans (p.ma x y _ _ hb.le hc.le)
  have h2 := (hf.left_le he).trans (p.mb _ _ x y ha.le hd.le)
  have h3 : 1 - 0.038 ≤ p.c x y := by
    rcases p.cases3 0.064 0.038 y (by norm_num [In]) (by norm_num [In])
      ⟨by linarith,by linarith⟩ with h|h
    · exact h.2.2 x y hb.le le_rfl
    · have hu : 0.064 ≤ p.right := (clamp_range _).1
      exact False.elim (hd.not_ge (hu.trans ((hf.right_le he).trans (h.1 _ _ le_rfl le_rfl))))
  have hh : p.left + p.right - 1 + 0.462*0.4142 ≤ p.val x y := by
    unfold Profile.val
    linarith only [h1,h2,lower_s,mul_le_mul_of_nonneg_left h3 s_pos.le]
  linarith only [hh,sq_nonneg (p.val x y - 0.02375)]

theorem price : 0.000001 ≤ ∫ z, f z ∂pairLaw := by
  by_contra! h
  have t := (add_le_add (add_le_add (hf.strip h) (hf.leg_bound h)) (hf.center h)).trans
    hf.sum_bound
  linarith only [t,h]

end Cover
#print axioms Cover.price

end
end NestedCut.Four.Rect
