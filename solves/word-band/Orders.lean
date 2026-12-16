import Mathlib
namespace FactorPoset.Filter
open Multiset
variable {x : Multiset ℕ} {a : ℕ}

lemma count_head (h : a ∈ x) :
    card x * (x.erase a).countPerms = x.countPerms * x.count a := by
  obtain ⟨y,rfl⟩ := exists_cons_of_mem h
  rw [erase_cons_head,card_cons,count_cons_self,countPerms_filter_ne a y,
    countPerms_filter_ne a (a ::ₘ y),card_cons,count_cons_self]
  simp only [filter_cons, ne_eq, not_true_eq_false, if_false, zero_add]
  rw [← mul_assoc,Nat.add_one_mul_choose_eq]
  ring

theorem count_heads (h : 0 < card x) :
    (∑ a ∈ x.toFinset, (x.erase a).countPerms) = x.countPerms := by
  apply Nat.eq_of_mul_eq_mul_left h
  rw [Finset.mul_sum]
  calc
    _ = ∑ a ∈ x.toFinset, x.countPerms * x.count a :=
      Finset.sum_congr rfl fun _ ha => count_head (mem_toFinset.mp ha)
    _ = _ := by rw [← Finset.mul_sum, toFinset_sum_count_eq, mul_comm]

#print axioms count_heads
end FactorPoset.Filter
