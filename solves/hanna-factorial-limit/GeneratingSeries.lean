import FactorialLimit
import Mathlib.RingTheory.PowerSeries.Log

namespace HannaFactorial

open Finset Filter PowerSeries
open scoped Topology

def seriesCoefficient (a : ℕ → ℤ) (n : ℕ) : ℚ :=
  if n ≤ 1 then 1 else ((a n : ℚ) * (4 * (n : ℚ))) / (aFactor n : ℚ)

def generatingSeries (a : ℕ → ℤ) : PowerSeries ℚ := PowerSeries.mk (seriesCoefficient a)

def logarithmicSeries (a : ℕ → ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (a n : ℚ) / n

private theorem derivative_log_mul_series {B : PowerSeries ℚ} (hB : constantCoeff B = 1) :
    B * derivative ℚ (logOf B) = derivative ℚ B := by
  have hsub : HasSubst (B - 1) := HasSubst.of_constantCoeff_zero' (by simp [hB])
  have hbase : (derivative ℚ (log ℚ)) * (1 + X) = 1 := by
    rw [deriv_log, mul_add, mul_one]
    ext (_ | n)
    · simp
    · simp [coeff_succ_mul_X, pow_succ]
  have hsubst := congrArg (fun G : PowerSeries ℚ => G.subst (B - 1)) hbase
  rw [subst_mul hsub, subst_add hsub, subst_X hsub] at hsubst
  have hOne : (1 : PowerSeries ℚ).subst (B - 1) = 1 := by
    rw [← coe_substAlgHom hsub, map_one]
  rw [hOne] at hsubst
  have hsum : 1 + (B - 1) = B := by ring
  rw [hsum] at hsubst
  rw [logOf_eq, derivative_subst hsub, map_sub, derivative_one, sub_zero,
    ← mul_assoc, mul_comm B, hsubst, one_mul]

private theorem derivative_logarithmic_coeff (a : ℕ → ℤ) (n : ℕ) :
    coeff n (derivative ℚ (logarithmicSeries a)) = (a (n + 1) : ℚ) := by
  rw [coeff_derivative, logarithmicSeries, coeff_mk]
  push_cast
  have h : ((n : ℚ) + 1) ≠ 0 := by positivity
  field_simp

theorem satisfies_of_original_series (a : ℕ → ℤ)
    (ha : logarithmicSeries a = logOf (generatingSeries a)) : Satisfies a := by
  have hc : constantCoeff (generatingSeries a) = 1 := by simp [generatingSeries, seriesCoefficient]
  have hderiv := derivative_log_mul_series hc
  rw [← ha] at hderiv
  have hcoeff (n : ℕ) (hn : 1 ≤ n) :
      ∑ k ∈ range n, seriesCoefficient a k * (a (n - k) : ℚ) =
        seriesCoefficient a n * (n : ℚ) := by
    have heq := congrArg (coeff (n - 1)) hderiv
    rw [coeff_mul, coeff_derivative, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at heq
    have h : n - 1 + 1 = n := by omega
    have hcast : ((n - 1 : ℕ) : ℚ) + 1 = (n : ℚ) := by exact_mod_cast h
    simp only [generatingSeries, coeff_mk, derivative_logarithmic_coeff, h, hcast] at heq
    rw [show (n - 1).succ = n by omega] at heq
    rw [← heq]
    apply sum_congr rfl
    intro k hk
    rw [show n - 1 - k + 1 = n - k by have := mem_range.mp hk; omega]
  have ha1 : a 1 = 1 := by
    have h := hcoeff 1 (by decide)
    simp [seriesCoefficient] at h
    exact_mod_cast h
  refine ⟨ha1, fun n hn => ?_⟩
  have h := hcoeff n (by omega)
  have hset : range n = insert 0 (insert 1 (Icc 2 (n - 1))) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [hset, sum_insert (by simp), sum_insert (by simp)] at h
  simp only [seriesCoefficient, Nat.zero_le, if_true, one_mul, Nat.sub_zero, le_refl] at h
  rw [if_neg (by omega : ¬n ≤ 1)] at h
  have hsum : (∑ k ∈ Icc 2 (n - 1),
      (if k ≤ 1 then 1 else (a k : ℚ) * (4 * (k : ℚ)) / aFactor k) * (a (n - k) : ℚ)) =
      ∑ k ∈ Icc 2 (n - 1), (a (n - k) : ℚ) * (a k : ℚ) * (4 * (k : ℚ)) / aFactor k := by
    apply sum_congr rfl
    intro k hk
    rw [if_neg (by have := (mem_Icc.mp hk).1; omega)]
    ring
  rw [hsum] at h
  have hp : 0 < n ^ 2 := by positivity
  have hfactor : (aFactor n : ℚ) = 4 * (n : ℚ)^2 - 1 := by
    unfold aFactor
    rw [Nat.cast_sub (by omega : 1 ≤ 4 * n ^ 2)]
    push_cast
    rfl
  have hne : (aFactor n : ℚ) ≠ 0 := by exact_mod_cast (aFactor_pos (by omega : 1 ≤ n)).ne'
  field_simp [hne] at h
  simp only [hfactor] at h
  change (a n : ℚ) = (aFactor n : ℚ) * ((a (n - 1) : ℚ) +
    ∑ k ∈ Icc 2 (n - 1), (a (n - k) : ℚ) * (a k : ℚ) * (4 * (k : ℚ)) / aFactor k)
  rw [hfactor]
  simp only [mul_assoc] at h ⊢
  linear_combination -h

/-- The factorial-limit conjecture with the literal formal logarithm in the source. -/
theorem hanna_factorial_limit_original (a : ℕ → ℤ)
    (ha : logarithmicSeries a = logOf (generatingSeries a)) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n : ℕ => (a n : ℝ) /
      (4 ^ n * n.factorial * (n + 1).factorial)) atTop (𝓝 L) :=
  hanna_factorial_limit a (satisfies_of_original_series a ha)

#print axioms hanna_factorial_limit_original

end HannaFactorial
