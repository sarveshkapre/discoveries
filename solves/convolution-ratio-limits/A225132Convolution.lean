import Mathlib

namespace InverseThueMorse

open Finset

/-- An upper bound for the coefficients of the solution to a triangular
convolution equation. All input sequences are indexed from zero. -/
theorem convolution_bound
    {h p v : ℕ → ℝ} {B ρ : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ)
    (heq : ∀ n, v n + ∑ i ∈ range n, h (i+1) * v (n-(i+1)) = p n)
    (hp : ∀ n, |p n| * ρ^n ≤ B/2)
    (hh : ∀ n, ∑ i ∈ range n, |h (i+1)| * ρ^(i+1) ≤ 1/2) :
    ∀ n, |v n| * ρ^n ≤ B := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  ·
    have hre : v n = p n - ∑ i ∈ range n, h (i+1) * v (n-(i+1)) :=
      eq_sub_of_add_eq (heq n)
    calc
      |v n| * ρ^n ≤
          (|p n| + ∑ i ∈ range n, |h (i+1)| * |v (n-(i+1))|) * ρ^n := by
        gcongr
        rw [hre]
        have htri := abs_sub_le (p n) 0 (∑ i ∈ range n, h (i+1) * v (n-(i+1)))
        simp only [sub_zero, zero_sub, abs_neg] at htri
        refine htri.trans (add_le_add_right ?_ _)
        simpa only [Real.norm_eq_abs, abs_mul] using
          (norm_sum_le (range n) (fun i => h (i+1) * v (n-(i+1))))
      _ = |p n| * ρ^n + ∑ i ∈ range n,
          (|h (i+1)| * ρ^(i+1)) * (|v (n-(i+1))| * ρ^(n-(i+1))) := by
        rw [add_mul, sum_mul]
        congr 1
        apply sum_congr rfl
        intro i hi
        have hi' : i + 1 ≤ n := by
          have := mem_range.mp hi
          omega
        have hpow : ρ^n = ρ^(i+1) * ρ^(n-(i+1)) := by
          rw [← pow_add, Nat.add_sub_of_le hi']
        conv_lhs => rw [hpow]
        ring
      _ ≤ B/2 + ∑ i ∈ range n, (|h (i+1)| * ρ^(i+1)) * B := by
        refine add_le_add (hp n) (sum_le_sum fun i hi => ?_)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact ih _ (by have := mem_range.mp hi; omega)
      _ ≤ B/2 + (1/2) * B := by
        rw [← sum_mul]
        exact add_le_add_right (mul_le_mul_of_nonneg_right (hh n) hB) _
      _ = B := by ring

/-- The preceding exponential bound gives absolute summability. -/
theorem summable_of_weighted_bound
    {v : ℕ → ℝ} {B ρ : ℝ} (hρ : 1 < ρ)
    (hv : ∀ n, |v n| * ρ^n ≤ B) : Summable (fun n => |v n|) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hgeom : Summable (fun n : ℕ => (ρ⁻¹)^n) :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hρ)
  apply (hgeom.mul_left B).of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_)
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hρ0 n)]
  exact hv n

#print axioms convolution_bound
#print axioms summable_of_weighted_bound

end InverseThueMorse
