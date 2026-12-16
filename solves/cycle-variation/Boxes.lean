import FromRules
namespace NestedCut.Four.Rect
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


abbrev Pt := ℝ × ℝ
def box (a b c d : ℝ) : Set Pt := Ioo a b ×ˢ Ioo c d
lemma boxM (a b c d : ℝ) : MeasurableSet (box a b c d) :=
  measurableSet_Ioo.prod measurableSet_Ioo

def lower : Set Pt := {r | 0.003 < r.1 ∧ 0.003 < r.2 ∧
    (0.997 < r.1 ∨ 0.997 < r.2 ∨
     (r.1 < 0.022 ∧ r.2 < 0.978) ∨ (r.2 < 0.022 ∧ r.1 < 0.978) ∨
     (r.1 < 0.5 ∧ r.2 < 0.5))}

lemma lowerM : MeasurableSet lower := by
  have hx (a : ℝ) : MeasurableSet {z : Pt | a < z.1} :=
    measurableSet_lt measurable_const measurable_fst
  have hy (a : ℝ) : MeasurableSet {z : Pt | a < z.2} :=
    measurableSet_lt measurable_const measurable_snd
  have gx (a : ℝ) : MeasurableSet {z : Pt | z.1 < a} :=
    measurableSet_lt measurable_fst measurable_const
  have gy (a : ℝ) : MeasurableSet {z : Pt | z.2 < a} :=
    measurableSet_lt measurable_snd measurable_const
  exact (hx _).inter ((hy _).inter ((hx _).union ((hy _).union (((gx _).inter (gy _)).union
    (((gy _).inter (gx _)).union ((gx _).inter (gy _)))))))

lemma lower_swap {z : Pt} (h : z ∈ lower) : z.swap ∈ lower := by
  simp only [lower,mem_ofPred_eq,Prod.fst_swap,Prod.snd_swap] at h ⊢
  tauto

lemma separate {z : Pt} (h : z ∈ lower) : Profile.reflect z ∉ lower := by
  simp only [lower,mem_ofPred_eq,Profile.reflect] at h ⊢
  intro h'
  rcases h with ⟨_,_,h|h|⟨_,_⟩|⟨_,_⟩|⟨_,_⟩⟩ <;>
    rcases h' with ⟨_,_,h'|h'|⟨_,_⟩|⟨_,_⟩|⟨_,_⟩⟩ <;> linarith

lemma interval {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    unif.real (Ioo a b) = b-a := by
  have h : Ioo a b ⊆ Ioc (0:ℝ) 1 :=
    fun _ hu => ⟨ha.trans_lt hu.1,hu.2.le.trans hb⟩
  rw [Measure.real_def, unif, Measure.restrict_apply measurableSet_Ioo,
    inter_eq_self_of_subset_left h, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

structure Cover (p : Profile) (f : Pt → ℝ) : Prop where
  int : Integrable f pairLaw
  nn : ∀ z, 0 ≤ f z
  lb : ∀ z ∈ lower, p.sq z ≤ f z

namespace Cover
variable {p : Profile} {f : Pt → ℝ} (hf : Cover p f)
include hf

lemma swap : Cover p.swap (fun z => f z.swap) := by
  have h : MeasurePreserving Prod.swap pairLaw pairLaw := Measure.measurePreserving_swap
  refine ⟨h.integrable_comp_of_integrable hf.int,fun z => hf.nn _,?_⟩
  intro z hz
  rw [Profile.sq_swap]
  exact hf.lb _ (lower_swap hz)

lemma on_box {a b c d r : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (hc : 0 ≤ c) (hd : d ≤ 1) (hcd : c ≤ d)
    (h : ∀ x y, a < x → x < b → c < y → y < d →
        (x,y) ∈ lower ∧ r ≤ (p.val x y)^2) :
    (b-a)*(d-c)*r ≤ ∫ z in box a b c d, f z ∂pairLaw := by
  have hm : pairLaw.real (box a b c d) = (b-a)*(d-c) := by
    rw [← interval ha hb hab, ← interval hc hd hcd]
    simp only [Measure.real_def,box,pairLaw,Measure.prod_prod,ENNReal.toReal_mul]
  rw [← hm,← smul_eq_mul,← setIntegral_const]
  apply setIntegral_mono_on (integrable_const _).integrableOn hf.int.integrableOn (boxM _ _ _ _)
  rintro ⟨x,y⟩ ⟨⟨h1,h2⟩,h3,h4⟩
  have hp := h x y h1 h2 h3 h4
  exact hp.2.trans (hf.lb _ hp.1)

lemma subset_cost (u : Set Pt) : (∫ z in u, f z ∂pairLaw) ≤ ∫ z, f z ∂pairLaw :=
  setIntegral_le_integral hf.int (ae_of_all _ hf.nn)

lemma alone {a b c d r : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b)
    (hc : 0 ≤ c) (hd : d ≤ 1) (hcd : c ≤ d)
    (h : ∀ x y, a < x → x < b → c < y → y < d →
        (x,y) ∈ lower ∧ r ≤ (p.val x y)^2) :
    (b-a)*(d-c)*r ≤ ∫ z, f z ∂pairLaw :=
  (hf.on_box ha hb hab hc hd hcd h).trans (hf.subset_cost _)

end Cover

end
end NestedCut.Four.Rect
