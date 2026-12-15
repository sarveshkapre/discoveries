import SlotBound

namespace CoverPowers
variable {ι : Type} [DecidableEq ι]

omit [DecidableEq ι] in
theorem aggregate {T : Finset ι} {f : ι → ℝ} {d c : ℝ}
    (hc : 0 ≤ c) (hs : (T.card:ℝ) ≤ d)
    (hf : ∀ j ∈ T, 0 ≤ f j)
    (h : ∀ j ∈ T, d * f j ≤ c) : ∑ j ∈ T, f j ≤ c := by
  rcases T.eq_empty_or_nonempty with rfl | hn
  · simpa using hc
  obtain ⟨z,hz,hm⟩ := Finset.exists_max_image T f hn
  have hs' := Finset.sum_le_card_nsmul T f (f z) hm
  rw [nsmul_eq_mul] at hs'
  exact hs'.trans ((mul_le_mul_of_nonneg_right hs (hf z hz)).trans (h z hz))

theorem earlier_budget {w L : ι → ℝ} {B T : Finset ι} {R : ℝ} {i : ι}
    (hi : i ∈ B) (hw : ∀ j ∈ B, 0 < w j) (hl : ∀ j ∈ B, 0 ≤ L j)
    (hi' : L i ≤ 1)
    (h : ∀ j ∈ B, w i ≤ w j →
      ((B.card:ℝ)-1) * (w j * L j) ≤ max (w i) (R-w i)*(1-L i))
    (hs : T ⊆ B) (hne : i ∉ T) (hm : ∀ j ∈ T, w i ≤ w j) :
    (∑ j ∈ T, w j * L j) ≤ max (w i) (R-w i)*(1-L i) := by
  have he : T ⊆ B.erase i := by
    intro j hj
    exact Finset.mem_erase.mpr ⟨fun e => hne (e ▸ hj), hs hj⟩
  have ht : (T.card:ℝ) ≤ (B.card:ℝ)-1 := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (Nat.add_le_add_right (Finset.card_le_card he) 1).trans_eq
      (Finset.card_erase_add_one hi)
  refine aggregate (mul_nonneg ((hw i hi).le.trans (le_max_left _ _)) (sub_nonneg.mpr hi')) ht ?_ ?_
  · exact fun j hj => mul_nonneg (hw j (hs hj)).le (hl j (hs hj))
  · exact fun j hj => h j (hs hj) (hm j hj)

omit [DecidableEq ι] in
theorem late_budget {w L : ι → ℝ} {B : Finset ι} {i : ι} {x : ℝ}
    (hl : ∀ j ∈ B, 0 ≤ L j) (hi' : L i ≤ 1)
    (h : ∀ j ∈ B, x ≤ w j → (B.card:ℝ) * L j ≤ 1-L i) :
    (∑ j ∈ B, if x ≤ w j then L j else 0) ≤ 1-L i := by
  refine aggregate (sub_nonneg.mpr hi') (le_refl _) ?_ ?_
  · intro j hj
    split
    · exact hl j hj
    · exact le_refl _
  · intro j hj
    split
    · exact h j hj (by assumption)
    · rw [mul_zero]
      exact sub_nonneg.mpr hi'

end CoverPowers
#print axioms CoverPowers.earlier_budget
#print axioms CoverPowers.late_budget
