import Tree
namespace FactorPoset.Filter
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}

namespace Tree
open Finset

lemma square (N : ℕ) :
    (∑ n ∈ Ico 2 (N+1), ∑ p ∈ splits n, mass p.1 * mass p.2) ≤
      (∑ a ∈ Ico 2 N, mass a)^2 := by
  have disj : (↑(Ico 2 (N+1)) : Set ℕ).PairwiseDisjoint splits := by
    intro i _ j _ ne
    exact disjoint_left.mpr fun p hi hj => ne ((criteria.mp hi).2.2.symm.trans (criteria.mp hj).2.2)
  have ss : (Ico 2 (N+1)).biUnion splits ⊆ (Ico 2 N) ×ˢ (Ico 2 N) := by
    intro p hp
    obtain ⟨n,hn,hp⟩ := mem_biUnion.mp hp
    have t : Ico 2 n ⊆ Ico 2 N := Ico_subset_Ico le_rfl (Nat.le_of_lt_succ (mem_Ico.mp hn).2)
    obtain ⟨u,v⟩ := mem_product.mp (mem_filter.mp hp).1
    exact mem_product.mpr ⟨t u,t v⟩
  rw [←sum_biUnion disj]
  apply (sum_le_sum_of_subset_of_nonneg ss (fun p _ _ => mul_nonneg (nonneg p.1) (nonneg p.2))).trans
  rw [sum_product,sq,sum_mul]
  simp only [←mul_sum,le_refl]

theorem bounded (N : ℕ) : ∑ n ∈ Ico 2 N, mass n ≤ 1/2 := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    conv_lhs => arg 2;ext n;rw [unfold_mass n]
    rw [sum_add_distrib]
    have h := pow_le_pow_left₀ (sum_nonneg (s:=Ico 2 N) (fun n _ => nonneg n)) ih 2
    linarith [square N,seed_bound (N+1)]

theorem cap {n : ℕ} (hn : 1 < n) : mass n ≤ 1/2 := by
  have h : n ∈ Ico 2 (n+1) := mem_Ico.mpr ⟨hn,by omega⟩
  exact (single_le_sum (fun i _ => nonneg i) h).trans (bounded _)

#print axioms cap
end Tree

end
end FactorPoset.Filter
