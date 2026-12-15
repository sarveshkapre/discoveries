import AssembleSlots

namespace CoverPowers
variable {ι : Type} [DecidableEq ι]

/-- The scalar hypotheses are for a particular split and weight vector.
The proof of their uniform analytic validity is given in the article. -/
def SplitWorks (V : Finset ι) (w : ι → ℝ) (p : ℝ) :=
  ∃ (B U : Finset ι) (R : ℝ), B ∪ U = V ∧ Disjoint B U ∧ 0 < R ∧ R ≤ 1 ∧
    (∀ i ∈ B, 0 < w i) ∧ (∀ i ∈ U, R ≤ 1 - U.card * w i) ∧
    (∀ i ∈ B, ∀ j ∈ B, w i ≤ w j →
      ((B.card:ℝ)-1) * (w j * (1-(w j)^p)) ≤ max (w i) (R-w i)*(w i)^p) ∧
    (∀ i ∈ U, ∀ j ∈ B, 1 - U.card * w i ≤ w j → (B.card:ℝ) * (1-(w j)^p) ≤ (w i)^p)

theorem savings {V : Finset ι} {w c : ι → ℝ} {p : ℝ} (hp : 0 ≤ p)
    (hw : ∀ i ∈ V, 0 ≤ w i ∧ w i < 1) (hc : ∀ i ∈ V, 0 ≤ c i)
    (splitok : SplitWorks V w p) :
    ∃ s, s ⊆ V ∧ load w s < 1 ∧ load c (V \ s) ≤ ∑ i ∈ V, c i * (w i)^p := by
  obtain ⟨B,U,R,rfl,hd,hr,hr',hb,hu,hs,ht⟩ := splitok
  let L := fun i => 1 - (w i)^p
  have lh (i) (hi : i ∈ B ∪ U) : L i ≤ 1 :=
    sub_le_self _ (Real.rpow_nonneg (hw i hi).1 _)
  have ll (i) (hi : i ∈ B) : 0 ≤ L i := by
    obtain ⟨hw₀,hw₁⟩ := hw i (Finset.mem_union_left _ hi)
    exact sub_nonneg.mpr (Real.rpow_le_one hw₀ hw₁.le hp)
  obtain ⟨E,e,he⟩ := pack hd hr hr' (fun i hi => (hw i (Finset.mem_union_right _ hi)).1) hb
    (fun i hi => (hw i (Finset.mem_union_left _ hi)).2) ll lh hu
    (by simpa only [L, sub_sub_cancel] using hs)
    (by simpa only [L, sub_sub_cancel] using ht)
  simpa only [L,sub_sub_cancel] using affordable e he hc

noncomputable def short (x : ι → ℝ) (i : ι) : ℝ := if x i < 1 then x i else 0

/-- Delete the coordinates at least one from a light set. Their cost
can be charged in full to the original power sum. -/
theorem power_pair {V : Finset ι} {x y : ι → ℝ} {p : ℝ} (hp : 0 < p)
    (hx : ∀ i ∈ V, 0 ≤ x i) (hy : ∀ i ∈ V, 0 ≤ y i)
    (hcross : ∀ s ⊆ V, load x s < 1 → 1 ≤ load y (V \ s))
    (h : SplitWorks V (short x) p) : 1 ≤ ∑ i ∈ V, y i * (x i)^p := by
  have hw (i) (hi : i ∈ V) : 0 ≤ short x i ∧ short x i < 1 := by
    unfold short
    split
    · exact ⟨hx i hi,by assumption⟩
    · norm_num
  obtain ⟨s,hs,hm,ha⟩ := savings hp.le hw hy h
  let t := s.filter fun i => x i < 1
  have tsub : t ⊆ V := (Finset.filter_subset ..).trans hs
  have ht : load x t < 1 := by
    unfold load t
    rw [Finset.sum_filter]
    exact hm
  refine (hcross t tsub ht).trans ?_
  rw [weighted y (Finset.sdiff_subset : V \ t ⊆ V)]
  rw [weighted y (Finset.sdiff_subset : V \ s ⊆ V)] at ha
  have diff : (∑ i ∈ V, (y i * ind i (V \ t) - y i * ind i (V \ s))) ≤
      ∑ i ∈ V, (y i * (x i)^p - y i * (short x i)^p) := by
    apply Finset.sum_le_sum
    intro i hi
    by_cases hlt : x i < 1
    · simp [t,ind,short,hlt]
    have hu : (1:ℝ) ≤ (x i)^p := Real.one_le_rpow (le_of_not_gt hlt) hp.le
    have hv := mul_le_mul_of_nonneg_left hu (hy i hi)
    have hz : 0 ≤ y i * ind i (V \ s) := by
      apply mul_nonneg (hy i hi)
      unfold ind
      split <;> norm_num
    have hit : i ∈ V \ t := Finset.mem_sdiff.mpr ⟨hi,fun e => hlt (Finset.mem_filter.mp e).2⟩
    have he : ind i (V \ t) = 1 := ite_eq_left hit
    have hx0 : (short x i)^p = 0 := by simp [short,hlt,Real.zero_rpow hp.ne']
    rw [he,hx0]
    linarith
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib] at diff
  linarith

end CoverPowers
#print axioms CoverPowers.savings
#print axioms CoverPowers.power_pair
