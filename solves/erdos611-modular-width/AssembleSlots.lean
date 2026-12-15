import SmallSlots
import LargeSlots
import SlotNumerics

namespace CoverPowers

variable {ι : Type} [DecidableEq ι]

/-- The two scalar estimates imply simultaneous marginal bounds. -/
theorem pack {w L : ι → ℝ} {R : ℝ} {B U : Finset ι}
    (hd : Disjoint B U) (hr : 0 < R) (hr' : R ≤ 1)
    (hwu : ∀ i ∈ U, 0 ≤ w i) (hw : ∀ i ∈ B, 0 < w i)
    (hw' : ∀ i ∈ B, w i < 1)
    (hl : ∀ j ∈ B, 0 ≤ L j) (hl' : ∀ i ∈ B ∪ U, L i ≤ 1)
    (hru : ∀ i ∈ U, R ≤ 1 - U.card * w i)
    (hB : ∀ i ∈ B, ∀ j ∈ B, w i ≤ w j →
      ((B.card:ℝ)-1) * (w j * L j) ≤ max (w i) (R-w i)*(1-L i))
    (hU : ∀ i ∈ U, ∀ j ∈ B, 1 - U.card * w i ≤ w j → (B.card:ℝ) * L j ≤ 1-L i) :
    ∃ E, Mix (fun s => s ⊆ B ∪ U ∧ load w s < 1) E ∧ ∀ i ∈ B ∪ U, L i ≤ E (ind i) := by
  obtain ⟨E,e,hm⟩ := large_mix hr hw hl fun i hi _ =>
    earlier_budget hi hw hl (hl' i (Finset.mem_union_left _ hi)) (hB i hi)
  have hg (s) (hs : Ready w R B s) : finish w U s ⊆ B ∪ U ∧ load w (finish w U s) < 1 :=
    ⟨Finset.union_subset_union hs.1 (Finset.filter_subset ..),safe_finish hwu hw' hr' hd hs⟩
  refine ⟨_,e.move (finish w U) hg,?_⟩
  intro i hi
  rcases Finset.mem_union.mp hi with hb | hu
  · rw [← hm i hb]
    apply e.mono
    intro s _
    by_cases h : i ∈ s
    · have hit : i ∈ finish w U s := Finset.mem_union_left _ h
      simp only [ind,ite_eq_left h,ite_eq_left hit, le_refl]
    · simp only [ind,ite_eq_right h]
      split <;> norm_num
  · exact tiny_chance e hm hu (hru i hu) (late_budget hl (hl' i hi) (hU i hu))

theorem affordable {w L c : ι → ℝ} {V : Finset ι}
    {E : (Finset ι → ℝ) → ℝ}
    (e : Mix (fun s => s ⊆ V ∧ load w s < 1) E)
    (hm : ∀ i ∈ V, L i ≤ E (ind i)) (hc : ∀ i ∈ V, 0 ≤ c i) :
    ∃ s, s ⊆ V ∧ load w s < 1 ∧ load c (V \ s) ≤ ∑ i ∈ V, c i * (1 - L i) := by
  obtain ⟨s,⟨hs,hlt⟩,ha⟩ := e.witness (load c)
  refine ⟨s,hs,hlt,?_⟩
  have he : E (load c) = ∑ i ∈ V, c i * E (ind i) := by
    calc
      _ = E (fun t => ∑ i ∈ V, c i * ind i t) := e.congr fun t ht => weighted c ht.1
      _ = _ := by rw [e.sum V (fun i t => c i * ind i t)]; simp only [e.scale]
  have hsum : (∑ i ∈ V, c i * L i) ≤ load c s := by
    refine le_trans ?_ ha
    rw [he]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hm i hi) (hc i hi)
  have hpart : load c (V \ s) + load c s = load c V := Finset.sum_sdiff hs
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib]
  change load c (V \ s) ≤ load c V - _
  linarith

end CoverPowers
#print axioms CoverPowers.pack
#print axioms CoverPowers.affordable
