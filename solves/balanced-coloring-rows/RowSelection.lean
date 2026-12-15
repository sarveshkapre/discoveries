import Mathlib

/-! Extend the subset bound to independent inclusion weights by
    conditioning on the last element. No probability library is needed. -/
namespace RowSelection
open Finset
variable {V : Type*} [DecidableEq V]

theorem fractional (s : Finset V) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (a : V → ℝ) (W : ℝ)
    (cap : ∀ t ⊆ s, 2 * (∑ i ∈ t, a i) ≤ 2*W + t.card * ((t.card : ℝ)-1)) :
    2 * (∑ i ∈ s, w i * a i) ≤ 2*W + (∑ i ∈ s, w i)^2 := by
  induction s using Finset.induction_on generalizing a W with
  | empty =>
    have e := cap ∅ (by simp)
    simpa using e
  | @insert x s hx ih =>
    have c₀ := ih a W (fun t ht => cap t (Subset.trans ht (subset_insert ..)))
    have c₁ : 2 * (∑ i ∈ s, w i * (a i - 1)) ≤
        2*(W-a x) + (∑ i ∈ s, w i)^2 := by
      apply ih (fun i => a i - 1)
      intro t ht
      have hxt : x ∉ t := fun h => hx (ht h)
      have b := cap (insert x t) (Finset.insert_subset_insert x ht)
      rw [sum_insert hxt,card_insert_of_notMem hxt] at b
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
      push_cast at *
      linarith
    simp only [mul_sub, mul_one, sum_sub_distrib] at c₁
    rw [sum_insert hx, sum_insert hx]
    have hy := mul_le_mul_of_nonneg_left c₁ (hw x).1
    have hz := mul_le_mul_of_nonneg_left c₀ (sub_nonneg.mpr (hw x).2)
    linarith [sq_nonneg (w x)]

theorem arrivals (s : Finset V) (w n : V → ℝ) (r d M : ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (cap : ∀ t ⊆ s, 2 * (∑ i ∈ t, (r * (n i - d) - 1)) ≤
       2*(M-(r-1)*r*d) + t.card * ((t.card : ℝ)-1))
    (mass : 7*(∑ i ∈ s, w i) ≤ 2*r) :
    (r-1)*r*d + r * (∑ i ∈ s, w i*(n i-d-1/7)) ≤ M + (∑ i ∈ s, w i) := by
  have h := fractional s w hw (fun i => r*(n i-d)-1) (M-(r-1)*r*d) cap
  have eq (i : V) : w i * (r*(n i-d)-1) =
      r*(w i*(n i-d-1/7)) + (r/7-1)*w i := by ring
  simp_rw [eq] at h
  rw [sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
  have p : 0 ≤ ∑ i ∈ s, w i := sum_nonneg (fun i _ => (hw i).1)
  linarith [mul_le_mul_of_nonneg_right mass p]

#print axioms fractional
#print axioms arrivals
end RowSelection
