import PowerPair
import PowerBudgets

namespace CoverPowers
variable {ι : Type} [DecidableEq ι]

theorem Parameters.split {V : Finset ι} {w : ι → ℝ} {p a : ℝ}
    (h : Parameters V.card p a) (hw : ∀ i ∈ V, 0 ≤ w i ∧ w i < 1) :
    SplitWorks V w p := by
  let B := V.filter fun i => a ≤ w i
  let U := V \ B
  have hsub : B ⊆ V := Finset.filter_subset ..
  have hunion : B ∪ U = V := Finset.union_sdiff_of_subset hsub
  have hd : Disjoint B U := Finset.disjoint_sdiff
  have hwB (i) (hi : i ∈ B) : a ≤ w i := (Finset.mem_filter.mp hi).2
  have hwU (i) (hi : i ∈ U) : w i < a := by
    have he := Finset.mem_sdiff.mp hi
    exact lt_of_not_ge fun hs => he.2 (Finset.mem_filter.mpr ⟨he.1,hs⟩)
  have hs : (B.card:ℝ) + U.card = V.card := by
    exact_mod_cast (Finset.card_union_of_disjoint hd).symm.trans (congrArg Finset.card hunion)
  have hb := h.budget
  have ha := h.cut
  have hB (i) (hi : i ∈ B) : 0 < w i := ha.trans_le (hwB i hi)
  rcases B.eq_empty_or_nonempty with he | hn
  · have huv : U = V := by simpa [he] using hunion
    have hh : 0 < V.card := by
      have ho : (0:ℝ) < V.card := by linarith [h.order]
      exact_mod_cast ho
    obtain ⟨i,hi,hm⟩ := Finset.exists_max_image V w (Finset.card_pos.mp hh)
    have hp : 0 < 1 - (V.card:ℝ) * w i := by
      linarith only [hb,mul_lt_mul_of_pos_left (hwU i (huv.symm ▸ hi)) (Nat.cast_pos.mpr hh : (0:ℝ) < V.card)]
    refine ⟨B,U,_,hunion,hd,hp,sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (hw i hi).1),hB,?_,?_,?_⟩
    · rw [huv]
      exact fun j hj => sub_le_sub_left (mul_le_mul_of_nonneg_left (hm j hj) (Nat.cast_nonneg _)) _
    · simp [he]
    · simp [he]
  have hm : 1 ≤ (B.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
  have hr : 0 < 1 - (U.card:ℝ) * a := by
    linarith only [hb,ha,mul_le_mul_of_nonneg_right hm ha.le,congrArg (· * a) hs]
  refine ⟨B,U,_,hunion,hd,hr,sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) ha.le),hB,?_,?_,?_⟩
  · exact fun j hj => sub_le_sub_left (mul_le_mul_of_nonneg_left (hwU j hj).le (Nat.cast_nonneg _)) _
  · intro i hi j hj hij
    have hk : (U.card:ℝ) = 0 ∨ 1 ≤ (U.card:ℝ) := by
      rcases Nat.eq_zero_or_pos U.card with hw|hw
      · left
        simp [hw]
      right
      exact_mod_cast hw
    by_cases ht : B.card = 1
    · rw [ht,Nat.cast_one,sub_self,zero_mul]
      exact mul_nonneg ((hB i hi).le.trans (le_max_left _ _)) (Real.rpow_nonneg (hB i hi).le _)
    have hb' : 2 ≤ (B.card:ℝ) := by
      have := Finset.card_pos.mpr hn
      exact_mod_cast (show 2 ≤ B.card by omega)
    exact h.early hs hk hb' (hwB i hi) hij (hw j (hsub hj)).2.le
  · intro i hi j _ hz
    have hk : 1 ≤ (U.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨i,hi⟩
    exact h.late hs hk hm (hw i (Finset.mem_sdiff.mp hi).1).1 (hwU i hi).le hz

end CoverPowers
#print axioms CoverPowers.Parameters.split
