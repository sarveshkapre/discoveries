import PowerPair

namespace CoverPowers

variable {ι : Type} [DecidableEq ι]

/-- Every partition of the quotient either contains a full support
on the left or a hitting set on the right. -/
def Cross (V : Finset ι) (a b : ι → ℝ) (I T : ℝ) :=
  ∀ s ⊆ V, I ≤ load a s ∨ T ≤ load b (V \ s)

theorem cross_of_support {V : Finset ι} {a b : ι → ℝ} {I T : ℝ} {H : Set (Finset ι)}
    (ha : ∀ i ∈ V, 0 ≤ a i)
    (he : ∀ e ∈ H, e ⊆ V ∧ I ≤ load a e)
    (ht : ∀ t ⊆ V, (∀ e ∈ H, ∃ j ∈ e, j ∈ t) → T ≤ load b t) :
    Cross V a b I T := by
  intro s hs
  by_cases h : ∃ e ∈ H, e ⊆ s
  · obtain ⟨e,he',hsub⟩ := h
    left
    exact (he e he').2.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun i hi _ => ha i (hs hi)))
  right
  apply ht _ Finset.sdiff_subset
  intro e he'
  have hh : ¬e ⊆ s := fun hsub => h ⟨e, he', hsub⟩
  obtain ⟨j,hj,hjs⟩ := Finset.not_subset.mp hh
  exact ⟨j,hj,Finset.mem_sdiff.mpr ⟨(he e he').1 hj,hjs⟩⟩

theorem Cross.flip {V : Finset ι} {a b : ι → ℝ} {I T : ℝ}
    (h : Cross V a b I T) : Cross V b a T I := by
  intro s hs
  have e : V \ (V \ s) = s := by
    ext j
    simp only [Finset.mem_sdiff]
    exact ⟨fun hj => by by_contra hn; exact hj.2 ⟨hj.1,hn⟩,fun hj => ⟨hs hj,fun hn => hn.2 hj⟩⟩
  have r := h (V \ s) Finset.sdiff_subset
  rw [e] at r
  exact r.symm

theorem transfer {V : Finset ι} {a b : ι → ℝ} {I T p : ℝ}
    (hI : 0 < I) (hT : 0 < T) (hp : 0 < p)
    (ha : ∀ i ∈ V, 0 ≤ a i) (hb : ∀ i ∈ V, 0 ≤ b i)
    (h : Cross V a b I T)
    (hs : SplitWorks V (short fun i => a i / I) p) :
    I^p * T ≤ ∑ i ∈ V, (a i)^p * b i := by
  let x := fun i => a i / I
  let y := fun i => b i / T
  have hx (i) (hi : i ∈ V) : 0 ≤ x i := div_nonneg (ha i hi) hI.le
  have hy (i) (hi : i ∈ V) : 0 ≤ y i := div_nonneg (hb i hi) hT.le
  have hcross (s) (hsub : s ⊆ V) (hlt : load x s < 1) : 1 ≤ load y (V \ s) := by
    unfold load x at hlt
    rw [← Finset.sum_div, div_lt_iff₀ hI, one_mul] at hlt
    unfold load y
    rw [← Finset.sum_div, le_div_iff₀ hT, one_mul]
    exact (h s hsub).resolve_left (not_le.mpr hlt)
  have hpow := power_pair hp hx hy hcross hs
  have hn := mul_le_mul_of_nonneg_left hpow (mul_nonneg (Real.rpow_nonneg hI.le p) hT.le)
  rw [mul_one,Finset.mul_sum] at hn
  apply le_trans hn
  apply Finset.sum_le_sum
  intro i hi
  unfold x y
  rw [Real.div_rpow (ha i hi) hI.le]
  have hi' := Real.rpow_pos_of_pos hI p
  exact le_of_eq (by field_simp)

end CoverPowers
#print axioms CoverPowers.cross_of_support
#print axioms CoverPowers.Cross.flip
#print axioms CoverPowers.transfer
