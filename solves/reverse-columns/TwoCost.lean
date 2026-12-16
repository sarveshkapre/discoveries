import Second
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}

namespace Tree

lemma merge_mono (hx : High 1 x) (h : up x t) : bulk x ≤ bulk t := by
  induction h with
  | refl => exact le_rfl
  | tail e d ih =>
    obtain ⟨a,b,r,rfl,rfl⟩ := d
    obtain ⟨ha,hb,hr⟩ : 1<a ∧ 1<b ∧ High 1 r := by
      simpa only [high_cons] using high_mono hx e
    apply ih.trans
    rw [front,front,front,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (branch ha hb) (bulk_pos hr).le

lemma pair_ticket (hw : 1<w) (hx : High 1 x) (hb : 1<b) (m : w*b ∈ t)
    (sz : card t + 1 = card x) (eq : Krow w t x = -1) :
    ticket w x t ≤ 1/(b:ℝ)^3/4 := by
  have hu := Krow_reach (show Krow w t x ≠ 0 by omega)
  have hs := high_cons.mpr ⟨hw,hx⟩
  have h1 : fare w x t ≤ 1 := by
    rw [fare,eq]
    simp only [Int.cast_neg,Int.cast_one,abs_neg,abs_one,mul_one]
    exact div_le_one_of_le₀ (merge_mono hs hu) (bulk_pos (high_mono hs hu)).le
  have size : card (w ::ₘ x) - card t = 2 := by rw [card_cons];omega
  have mp : (w:ℝ)*b ≤ peak t := by exact_mod_cast le_peak m
  have hw' : 0 < (w:ℝ) := by exact_mod_cast (show 0 < w by omega)
  have pb : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  rw [ticket,size,show (2:ℝ)^2=4 by norm_num]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply le_trans (mul_le_mul h1 (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left hw'.le (mul_pos hw' pb) mp) 3)
    (by positivity) (by norm_num))
  field_simp;exact le_rfl

theorem second_budget (hw : 1<w) (hx : High 1 x) (hm : ∀ a ∈ x, a ≤ w)
    (T : Finset Bag) (h : ∀ t ∈ T, card t + 1 = card x ∧ Krow w t x ≠ 0) :
    ∑ t ∈ T, ticket w x t ≤ 1/4 := by
  have g := fun t (ht : t ∈ T) => two_shape hw hx hm (h t ht).1 (h t ht).2
  choose! A B R hAB using g
  have big : ∀ t ∈ T, B t ∈ Finset.Ico 2 (w+1) := by
    intro t ht
    obtain ⟨ha,ab,bw,_⟩ := hAB t ht
    exact Finset.mem_Ico.mpr ⟨by omega,by omega⟩
  rw [←Finset.sum_fiberwise_of_maps_to big]
  apply le_trans _ (div_le_div_of_nonneg_right (reciprocal (w+1)) (by norm_num : (0:ℝ) ≤ 4))
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro b hb
  have pb : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b from lt_of_lt_of_le (by decide) (Finset.mem_Ico.mp hb).1)
  let S := T.filter (fun t => B t = b)
  have small : S.card ≤ b := by
    rw [←Finset.card_range b]
    apply Finset.card_le_card_of_injOn A
    · intro t ht
      obtain ⟨m,e⟩ := Finset.mem_filter.mp ht
      exact Finset.mem_range.mpr ((hAB t m).2.1.trans_eq e)
    intro t ht u hu e
    obtain ⟨m,et⟩ := Finset.mem_filter.mp ht
    obtain ⟨n,eu⟩ := Finset.mem_filter.mp hu
    obtain ⟨_,_,_,p,q,_⟩ := hAB t m
    obtain ⟨_,_,_,p',q',_⟩ := hAB u n
    rw [e,et,←eu] at p q
    have eq := p.symm.trans p'
    simp at eq
    rw [eq] at q
    exact q.trans q'.symm
  calc
    _ ≤ ∑ _t ∈ S, 1/(b:ℝ)^3/4 := by
      apply Finset.sum_le_sum
      intro t ht
      obtain ⟨m,e⟩ := Finset.mem_filter.mp ht
      obtain ⟨ha,ab,_,_,eq,hk⟩ := hAB t m
      apply pair_ticket hw hx (by omega) _ (h t m).1 hk
      rw [eq,e];simp
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have hle : (S.card:ℝ) ≤ b := by exact_mod_cast small
      field_simp
      linarith

#print axioms second_budget
end Tree

end
end FactorPoset.Filter
