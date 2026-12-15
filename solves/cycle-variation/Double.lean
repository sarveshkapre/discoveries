import Inside
import Mathlib.MeasureTheory.Constructions.UnitInterval
namespace NestedCut.Four.Rect
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


lemma flipLaw : MeasurePreserving (fun x : ℝ => 1-x) unif unif := by
  have h := (volume.measurePreserving_sub_left (1:ℝ)).restrict_preimage
    (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))
  have he : (fun x : ℝ => 1-x) ⁻¹' Ioc 0 1 = Ico 0 1 := by
    ext x
    simp only [mem_preimage,mem_Ioc,mem_Ico]
    constructor <;> intro hx <;> constructor <;> linarith
  rw [he,Measure.restrict_congr_set (μ:=volume) Ico_ae_eq_Ioc] at h
  exact h

open Profile

lemma reflected : MeasurePreserving reflect pairLaw pairLaw := flipLaw.prod flipLaw

lemma mirror (f : Pt → ℝ) :
    (∫ z, f (reflect z) ∂pairLaw) = ∫ z, f z ∂pairLaw := by
  have hi : Function.Involutive reflect := by intro z; simp [reflect]
  let e : Pt ≃ᵐ Pt :=
    ⟨⟨reflect,reflect,hi,hi⟩,reflected.measurable,reflected.measurable⟩
  exact MeasurePreserving.integral_comp' (f:=e) reflected f

def part (p : Profile) := lower.indicator p.sq

lemma covered (p : Profile) (hp : Integrable p.sq pairLaw) : Cover p (part p) := by
  refine ⟨hp.indicator lowerM,?_,?_⟩
  · intro z
    unfold part
    by_cases h : z ∈ lower
    · rw [indicator_of_mem h]; exact sq_nonneg _
    · rw [indicator_of_notMem h]
  · intro z hz
    exact (indicator_of_mem hz p.sq).symm.le

lemma parts (p : Profile) (z : Pt) : part p z + part p.dual (reflect z) ≤ p.sq z := by
  have he : reflect (reflect z) = z := by simp [reflect]
  unfold part
  by_cases h : z ∈ lower
  · rw [indicator_of_mem h, indicator_of_notMem (separate h),add_zero]
  · rw [indicator_of_notMem h,zero_add]
    by_cases h' : reflect z ∈ lower
    · rw [indicator_of_mem h',sq_dual,he]
    · rw [indicator_of_notMem h']; exact sq_nonneg _

theorem twice (p : Profile) (hp : Integrable p.sq pairLaw) :
    0.000002 ≤ ∫ z, p.sq z ∂pairLaw := by
  have hd : Integrable p.dual.sq pairLaw := by
    rw [funext (sq_dual p)]
    exact reflected.integrable_comp_of_integrable hp
  have h1 := covered p hp
  have h2 := covered p.dual hd
  have h3 : Integrable (fun z => part p.dual (reflect z)) pairLaw :=
    reflected.integrable_comp_of_integrable h2.int
  have h4 : (∫ z, part p z + part p.dual (reflect z) ∂pairLaw) ≤
      ∫ z, p.sq z ∂pairLaw := integral_mono (h1.int.add h3) hp (parts p)
  rw [integral_add h1.int h3,mirror] at h4
  linarith only [h1.price,h2.price,h4]

theorem positive {F : RealRule} (hf : BorelRule F) (hs : Sorted F) :
    0.000008 ≤ energy (mix F s) := by
  rw [profile_energy hf hs]
  linarith only [twice _ (profile_int hf hs)]
#print axioms positive

end
end NestedCut.Four.Rect
