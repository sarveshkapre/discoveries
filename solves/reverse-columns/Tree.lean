import Recovery
namespace FactorPoset.Filter
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}

namespace Tree
open Finset
variable {n N : ℕ}

def splits (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Ico 2 n) ×ˢ (Ico 2 n)).filter fun p => p.1*p.2 = n

lemma criteria {p : ℕ × ℕ} : p ∈ splits n ↔ 1 < p.1 ∧ 1 < p.2 ∧ p.1*p.2 = n := by
  simp only [splits,mem_filter,mem_product,mem_Ico]
  constructor
  · exact fun h => ⟨h.1.1.1,h.1.2.1,h.2⟩
  rintro ⟨u,v,rfl⟩
  exact ⟨⟨⟨u,by nlinarith⟩,⟨v,by nlinarith⟩⟩,rfl⟩

def seed (n : ℕ) : ℝ := 1/(n:ℝ)^4

def mass (n : ℕ) : ℝ :=
  seed n + ∑ p ∈ (splits n).attach, mass p.val.1 * mass p.val.2
termination_by n
decreasing_by
  · exact (mem_Ico.mp (mem_product.mp (mem_filter.mp p.property).1).1).2
  · exact (mem_Ico.mp (mem_product.mp (mem_filter.mp p.property).1).2).2

lemma unfold_mass (n : ℕ) :
    mass n = seed n + ∑ p ∈ splits n, mass p.1 * mass p.2 := by
  rw [mass.eq_1 n,Finset.sum_attach (splits n) (fun p => mass p.1 * mass p.2)]

lemma minimum (n : ℕ) : seed n ≤ mass n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [unfold_mass]
    apply le_add_of_nonneg_right
    apply sum_nonneg
    intro p hp
    have e := mem_product.mp (mem_filter.mp hp).1
    exact mul_nonneg (le_trans (by unfold seed;positivity) (ih _ (mem_Ico.mp e.1).2))
      (le_trans (by unfold seed;positivity) (ih _ (mem_Ico.mp e.2).2))

lemma nonneg (n : ℕ) : 0 ≤ mass n := (show 0 ≤ seed n by unfold seed;positivity).trans (minimum n)

lemma pos (hn : 1 < n) : 0 < mass n :=
  (show 0 < seed n by unfold seed; exact one_div_pos.mpr (pow_pos (by exact_mod_cast (show 0<n by omega)) _)).trans_le (minimum n)

lemma branches (n : ℕ) : ∑ p ∈ splits n, mass p.1 * mass p.2 ≤ mass n := by
  conv_rhs => rw [unfold_mass]
  exact le_add_of_nonneg_left (by unfold seed;positivity)

lemma branch (ha : 1 < a) (hb : 1 < b) : mass a * mass b ≤ mass (a*b) := by
  have m : (a,b) ∈ splits (a*b) := criteria.mpr ⟨ha,hb,rfl⟩
  exact (single_le_sum (f:=fun p : ℕ × ℕ => mass p.1 * mass p.2)
    (fun _ _ => mul_nonneg (nonneg _) (nonneg _)) m).trans (branches _)

lemma seed_bound (N : ℕ) : ∑ n ∈ Ico 2 N, seed n ≤ 1/4 := by
  by_cases lt : N < 2
  · rw [Ico_eq_empty_of_le lt.le,sum_empty];norm_num
  have aux : ∀ k : ℕ, ∑ n ∈ Ico 2 (k+2), seed n ≤ 1/4 - 1/(4*(k+1:ℝ)) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [show k.succ+2 = k+2+1 by omega,sum_Ico_succ_top (by omega)]
      apply (add_le_add_left ih _).trans
      unfold seed
      push_cast
      field_simp
      nlinarith [sq_nonneg (k:ℝ),pow_nonneg (Nat.cast_nonneg (α:=ℝ) k) 3]
  obtain ⟨k,rfl⟩ : ∃ k, N = k+2 := ⟨N-2,by omega⟩
  exact (aux k).trans (sub_le_self _ (by positivity))

#print axioms branch
end Tree

end
end FactorPoset.Filter
