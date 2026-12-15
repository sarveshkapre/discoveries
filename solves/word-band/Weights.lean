import DoubleRule
import Square
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p i j L : ℕ}

open Permutations

lemma partial_two (n : ℕ) :
    ∑ i ∈ Finset.range n, weight 2 (i+2) ≤ 2/3 - 2/(2*(n:ℝ)+3) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    apply (add_le_add_left ih _).trans
    rw [weight,Real.rpow_neg (by positivity),Real.rpow_two]
    push_cast
    field_simp
    nlinarith

lemma two_thirds (s : Finset ℕ) (h : ∀ a ∈ s, 1 < a) :
    ∑ a ∈ s, weight 2 a ≤ 2/3 := by
  let N := s.sup id
  have hs : s ⊆ (Finset.range N).image (fun i => i+2) := by
    intro a ha
    have b : a ≤ N := Finset.le_sup (f:=id) ha
    have c := h a ha
    exact Finset.mem_image.mpr ⟨a-2,Finset.mem_range.mpr (by omega),by omega⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg (f:=weight 2) hs
      (fun i _ _ => Real.rpow_nonneg (by positivity) _)).trans
  rw [Finset.sum_image (by intro a _ b _ g; dsimp at g; omega)]
  exact (partial_two N).trans (sub_le_self _ (by positivity))

lemma pair_weight (hx : High 1 x) (h : card x = 2) : 16*x.countPerms ≤ x.prod^2 := by
  obtain ⟨a,b,rfl⟩ := card_eq_two.mp h
  change High 1 (a ::ₘ b ::ₘ 0) at hx
  change 16*(a ::ₘ b ::ₘ (0:Bag)).countPerms ≤ (a ::ₘ b ::ₘ (0:Bag)).prod^2
  simp only [high_cons] at hx
  have ha := hx.1
  have hb := hx.2.1
  rw [prod_cons,prod_cons,prod_zero,mul_one]
  by_cases e : a = b
  · subst b
    have one : (a ::ₘ a ::ₘ (0:Bag)).countPerms = 1 := by
      have c := count_head (mem_cons_self a (a ::ₘ (0:Bag)))
      rw [erase_cons_head,words_fresh (notMem_zero _),count_cons_self,count_cons_self,
        count_eq_zero_of_notMem (notMem_zero _)] at c
      simp only [card_cons,card_zero,countPerms_zero] at c
      omega
    rw [one]
    have : 4 ≤ a*a := Nat.mul_le_mul ha ha
    nlinarith
  rw [all_orders (by simp [e]),card_cons,card_cons,card_zero]
  have : 6 ≤ a*b := by
    rcases lt_or_gt_of_ne e with l|l
    · exact Nat.mul_le_mul ha (show 3≤b by omega)
    exact Nat.mul_le_mul (show 3≤a by omega) hb
  norm_num [Nat.factorial]
  nlinarith

theorem tail_weight (hx : High 1 x) (h : card x = i+2) :
    (x.countPerms:ℝ) ≤ (2/3:ℝ)^i / 16 * (x.prod:ℝ)^2 := by
  induction i generalizing x with
  | zero =>
    have u : (16:ℝ)*x.countPerms ≤ (x.prod:ℝ)^2 := by exact_mod_cast pair_weight hx h
    rw [pow_zero];linarith
  | succ i ih =>
    let C := (2/3:ℝ)^i / 16 * (x.prod:ℝ)^2
    have est : ∀ a ∈ x.toFinset, ((x.erase a).countPerms:ℝ) ≤ C * weight 2 a := by
      intro a ha
      obtain ⟨r,rfl⟩ := exists_cons_of_mem (mem_toFinset.mp ha)
      rw [high_cons] at hx
      rw [card_cons] at h
      rw [erase_cons_head]
      apply (ih hx.2 (by omega)).trans
      have pos : 0 < (a:ℝ) := by exact_mod_cast (show 0<a by omega)
      unfold C
      rw [prod_cons,Nat.cast_mul,weight,Real.rpow_neg (by positivity),Real.rpow_two]
      field_simp
      exact le_rfl
    have g := two_thirds x.toFinset fun a ha => hx a (mem_toFinset.mp ha)
    have e := Finset.sum_le_sum est
    rw [←Nat.cast_sum,count_heads (by omega),←Finset.mul_sum] at e
    apply e.trans
    refine (mul_le_mul_of_nonneg_left g (show 0 ≤ C by unfold C;positivity)).trans ?_
    unfold C
    rw [pow_succ]
    exact le_of_eq (by ring)

#print axioms tail_weight
end
end FactorPoset.Filter
