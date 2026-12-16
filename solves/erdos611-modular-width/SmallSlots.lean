import SlotBound

namespace CoverPowers

variable {ι : Type} [DecidableEq ι]

noncomputable def extra (w : ι → ℝ) (U s : Finset ι) :=
  U.filter fun j => load w s < 1 - U.card * w j

noncomputable def finish (w : ι → ℝ) (U s : Finset ι) := s ∪ extra w U s

theorem safe_finish {w : ι → ℝ} {R : ℝ} {B U s : Finset ι}
    (hwu : ∀ i ∈ U, 0 ≤ w i) (hwb : ∀ i ∈ B, w i < 1)
    (hr : R ≤ 1) (hd : Disjoint B U) (hs : Ready w R B s) :
    load w (finish w U s) < 1 := by
  let T := extra w U s
  have ht : T ⊆ U := Finset.filter_subset ..
  have hsep : Disjoint s T := Disjoint.mono hs.1 ht hd
  change load w (s ∪ T) < 1
  unfold load
  rw [Finset.sum_union hsep]
  rcases T.eq_empty_or_nonempty with he | he
  · rw [he, Finset.sum_empty,add_zero]
    rcases hs with ⟨hsub,h|⟨j,rfl⟩⟩
    · exact lt_of_lt_of_le h hr
    · rw [Finset.sum_singleton]
      exact hwb j (hsub (Finset.mem_singleton_self j))
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image T w he
  have h := (Finset.mem_filter.mp hj).2
  have hle : (∑ i ∈ T, w i) ≤ U.card * w j := by
    apply le_trans (Finset.sum_le_card_nsmul T w _ hmax)
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card ht) (hwu j (ht hj))
  exact lt_of_le_of_lt (add_le_add le_rfl hle) (lt_sub_iff_add_lt.mp h)

theorem tiny_chance {w L : ι → ℝ} {R : ℝ} {B U : Finset ι} {i : ι}
    {E : (Finset ι → ℝ) → ℝ} (e : Mix (Ready w R B) E)
    (he : ∀ j ∈ B, E (ind j) = L j) (hi : i ∈ U)
    (hr : R ≤ 1 - U.card * w i)
    (hb : (∑ j ∈ B, (if 1 - U.card * w i ≤ w j then L j else 0)) ≤ 1 - L i) :
    L i ≤ E (fun s => ind i (finish w U s)) := by
  let F := fun s => ind i (finish w U s)
  let bad := fun (j : ι) (s : Finset ι) =>
    if 1 - U.card * w i ≤ w j then ind j s else 0
  have ht (j s) : 0 ≤ bad j s := by unfold bad ind; split_ifs <;> norm_num
  have hm : E (fun _ => 1) ≤ E (fun s => F s + ∑ j ∈ B, bad j s) := by
    apply e.mono
    intro s hs
    by_cases h : load w s < 1 - U.card * w i
    · have hit : i ∈ finish w U s := Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hi,h⟩)
      have hone : F s = 1 := ite_eq_left hit
      rw [hone]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => ht j s)
    have hn : 0 ≤ F s := by unfold F ind; split <;> norm_num
    refine le_trans ?_ (le_add_of_nonneg_left hn)
    obtain ⟨hs,hsmall|⟨j,rfl⟩⟩ := hs
    · exact False.elim (h (lt_of_lt_of_le hsmall hr))
    have hj : j ∈ B := hs (Finset.mem_singleton_self j)
    have hw : 1 - U.card * w i ≤ w j := by simpa [load] using le_of_not_gt h
    apply le_trans _ (Finset.single_le_sum (f:=fun z => bad z {j}) (fun z _ => ht z _) hj)
    simp only [bad, ite_eq_left hw, ind, Finset.mem_singleton_self, ↓reduceIte, le_refl]
  rw [e.const,e.add,e.sum B bad] at hm
  have hn : (∑ j ∈ B, E (bad j)) ≤ 1-L i := by
    apply le_trans _ hb
    apply Finset.sum_le_sum
    intro j hj
    unfold bad
    by_cases h : 1 - U.card * w i ≤ w j
    · simpa only [ite_eq_left h] using (he j hj).le
    · simp only [ite_eq_right h,e.const, le_refl]
  change L i ≤ E F
  linarith

end CoverPowers
#print axioms CoverPowers.safe_finish
#print axioms CoverPowers.tiny_chance
