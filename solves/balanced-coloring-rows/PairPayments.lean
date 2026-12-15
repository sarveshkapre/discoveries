import Mathlib

/-! Summing endpoint shares over missing edges, counted in both orders. -/
namespace PairPayments
open Finset
variable {V : Type*} [Fintype V]

theorem account (r : ℝ) (hr : 0 < r) (cost : V → ℝ) (pos : ∀ x, 0 ≤ cost x)
    (missing : V → Finset V) (symm : ∀ x y, y ∈ missing x ↔ x ∈ missing y)
    (paid : ∀ x y, y ∈ missing x →
      1 ≤ cost x / ((missing x).card / r) + cost y / ((missing y).card / r)) :
    ∑ x, ((missing x).card : ℝ) ≤ 2*r*∑ x, cost x := by
  classical
  let w := fun x => cost x / ((missing x).card / r)
  have d (x : V) : (∑ _y ∈ missing x, w x) ≤ r*cost x := by
    rw [sum_const,nsmul_eq_mul]
    by_cases h : (missing x).card = 0
    · simpa [h] using mul_nonneg hr.le (pos x)
    have h' : ((missing x).card : ℝ) ≠ 0 := by exact_mod_cast h
    unfold w
    exact le_of_eq (by field_simp)
  have flip : (∑ x, ∑ y ∈ missing x, w y) = ∑ x, ∑ _y ∈ missing x, w x := by
    calc
      _ = ∑ x, ∑ y, if y ∈ missing x then w y else 0 := by
        refine sum_congr rfl (fun x _ => ?_)
        rw [← sum_filter]
        simp
      _ = _ := by
        rw [sum_comm]
        refine sum_congr rfl (fun x _ => ?_)
        simp_rw [← symm x]
        rw [← sum_filter]
        simp
  calc
    _ = ∑ x, ∑ _y ∈ missing x, (1:ℝ) := by simp
    _ ≤ ∑ x, ∑ y ∈ missing x, (w x + w y) :=
      sum_le_sum (fun x _ => sum_le_sum (fun y h => paid x y h))
    _ = 2 * (∑ x, ∑ _y ∈ missing x, w x) := by
      simp only [sum_add_distrib,flip,two_mul]
    _ ≤ 2 * (∑ x, r * cost x) := by
      exact mul_le_mul_of_nonneg_left (sum_le_sum (fun x _ => d x)) (by norm_num)
    _ = _ := by rw [← mul_sum,mul_assoc]

theorem inconsistent (r M h C : ℝ) (small : h < r-1)
    (lower : 2*M ≤ 2*r*C) (upper : (r-1)+r*C ≤ M+h) : False := by
  linarith

#print axioms account
#print axioms inconsistent
end PairPayments
