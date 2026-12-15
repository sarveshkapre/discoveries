import Potential
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}

namespace Tree

lemma miss_mark (hw : 1<w) (hx : High 1 x) (ne : t ≠ w ::ₘ x) (nz : Krow w t x ≠ 0) :
    w ∉ t := by
  intro m
  obtain ⟨s,rfl⟩ := exists_cons_of_mem m
  have u : x ≠ s := by intro q;rw [q] at ne;contradiction
  exact nz (by rw [Krow_keep hw hx,point,if_neg u])

lemma immediate (hw : 1<w) (hx : High 1 x) (sz : card t = card x) (nz : Krow w t x ≠ 0) :
    Krow w t x = 1 ∧ ∃ a ∈ x, t = plug w x a := by
  have e := Krow_reach nz
  have h := miss_mark hw hx (show t ≠ w ::ₘ x by intro q;rw [q] at sz;simp at sz) nz
  constructor
  · rw [Krow.eq_1, if_pos e, Finset.sum_eq_zero,sub_zero]
    intro z _
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp z.property
    have lt : card z.val < card x := lt_of_not_ge (fun g => ne (up_same (mem_cone.mp mem) g).symm)
    by_contra non
    have q := up_same (Krow_reach non) (by rw [card_cons];omega)
    exact h (by rw [←q];simp)
  · rcases first_cases (up_adj e (by simp [sz])) with ⟨a,s,rfl,rfl⟩|⟨s,_,rfl⟩
    · exact ⟨a,by simp,by simp [plug]⟩
    · exact (h (by simp)).elim

lemma low_ticket (hw : 1 < w) (hx : High 1 x) (ha : a ∈ x) (eq : Krow w (plug w x a) x = 1) :
    ticket w x (plug w x a) ≤ 1/(a:ℝ)^2/4 := by
  obtain ⟨r,rfl⟩ := exists_cons_of_mem ha
  obtain ⟨h,rh⟩ := high_cons.mp hx
  simp only [plug,erase_cons_head] at eq ⊢
  have big := branch hw h
  have pp := bulk_pos rh
  have fare1 : fare w (a ::ₘ r) (w*a ::ₘ r) ≤ 1 := by
    rw [fare,eq,front,front,front]
    simp only [Int.cast_one,abs_one,mul_one]
    apply div_le_one_of_le₀ _ (mul_nonneg (nonneg _) pp.le)
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right big pp.le
  have size : card (w ::ₘ a ::ₘ r) - card (w*a ::ₘ r) = 1 := by simp
  have mp : (w:ℝ)*a ≤ peak (w*a ::ₘ r) := by exact_mod_cast le_peak (show w*a ∈ w*a ::ₘ r by simp)
  have hw' : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w by omega)
  have ha' : (2:ℝ) ≤ a := by exact_mod_cast h
  have pa : 0 < (a:ℝ) := by linarith
  rw [ticket,size,pow_one]
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul fare1 (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left hw'.le (mul_pos hw' pa) mp) 3)
      (by positivity) (by norm_num)) (by norm_num : (0:ℝ) ≤ 2))
  field_simp
  linarith

theorem first_budget (hw : 1<w) (hx : High 1 x) (hm : ∀ a ∈ x, a ≤ w)
    (T : Finset Bag) (h : ∀ t ∈ T, card t = card x ∧ Krow w t x ≠ 0) :
    ∑ t ∈ T, ticket w x t ≤ 1/4 := by
  have g : ∀ t ∈ T, ∃ a ∈ x, t = plug w x a := fun t ht =>
    (immediate hw hx (h t ht).1 (h t ht).2).2
  choose! f hf using g
  have inj : Set.InjOn f (↑T) := by
    intro t ht u hu e
    exact (hf t ht).2.trans ((congrArg (plug w x) e).trans (hf u hu).2.symm)
  have ss : T.image f ⊆ Finset.Ico 2 (w+1) := by
    intro a ha
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ha
    have m := (hf t ht).1
    exact Finset.mem_Ico.mpr ⟨hx _ m,Nat.lt_succ_of_le (hm _ m)⟩
  let g' := fun a : ℕ => 1/(a:ℝ)^2/4
  calc
    _ ≤ ∑ t ∈ T, g' (f t) := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨m,e⟩ := hf t ht
      conv_lhs => rw [e]
      apply low_ticket hw hx m
      rw [←e]
      exact (immediate hw hx (h t ht).1 (h t ht).2).1
    _ = ∑ a ∈ T.image f, g' a := (Finset.sum_image inj).symm
    _ ≤ ∑ a ∈ Finset.Ico 2 (w+1), g' a :=
      Finset.sum_le_sum_of_subset_of_nonneg ss (fun _ _ _ => by unfold g';positivity)
    _ ≤ _ := by
      unfold g';rw [←Finset.sum_div]
      exact div_le_div_of_nonneg_right (reciprocal _) (by norm_num)

#print axioms first_budget
end Tree

end
end FactorPoset.Filter
