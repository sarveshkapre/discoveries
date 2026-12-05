import Mathlib

open scoped BigOperators

namespace AdviceCounting

theorem falsePositiveBudget (bits : ℕ) :
    (2 : ℝ) ^ bits * (5 / 8 : ℝ) ^ (2 * (bits + 3)) ≤ 1 / 8 := by
  rw [pow_mul]
  calc
    _ ≤ (2 : ℝ) ^ bits * (1 / 2 : ℝ) ^ (bits + 3) := by
      gcongr
      norm_num
    _ = 1 / 8 := by
      rw [pow_add, ← mul_assoc, ← mul_pow]
      norm_num

theorem chooseBall (n radius : ℕ) (hr : radius ≤ n) :
    (∑ j ∈ Finset.range (radius + 1), (n.choose j : ℝ)) ≤
      (4 : ℝ) ^ radius * (5 / 4 : ℝ) ^ n := by
  have hweight (j : ℕ) (hj : j ≤ radius) :
      1 ≤ (4 : ℝ) ^ radius * (1 / 4 : ℝ) ^ j := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hj
    have hpos : 0 < (4 : ℝ) ^ j := by positivity
    rwa [one_div_pow, mul_one_div, le_div_iff₀ hpos, one_mul]
  calc
    _ ≤ ∑ j ∈ Finset.range (radius + 1),
        (4 : ℝ) ^ radius * ((1 / 4 : ℝ) ^ j * (n.choose j : ℝ)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ≤ radius := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simpa only [mul_assoc, one_mul] using
        mul_le_mul_of_nonneg_right (hweight j hj') (by positivity : 0 ≤ (n.choose j : ℝ))
    _ = (4 : ℝ) ^ radius * ∑ j ∈ Finset.range (radius + 1),
        (1 / 4 : ℝ) ^ j * (n.choose j : ℝ) := by rw [Finset.mul_sum]
    _ ≤ (4 : ℝ) ^ radius * ∑ j ∈ Finset.range (n + 1),
        (1 / 4 : ℝ) ^ j * (n.choose j : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hr))
      intro j _ _
      positivity
    _ = _ := by
      rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, add_pow]
      simp

theorem adviceBudget (a s quarter : ℕ)
    (coverage : (2 : ℕ) ^ (4 * quarter) ≤
      (2 : ℕ) ^ (2 * s * a) * (2 : ℕ) ^ (3 * quarter)) :
    quarter ≤ 2 * s * a := by
  rw [← pow_add] at coverage
  have h : 4 * quarter ≤ 2 * s * a + 3 * quarter :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp coverage
  omega

end AdviceCounting

#print axioms AdviceCounting.falsePositiveBudget
#print axioms AdviceCounting.chooseBall
#print axioms AdviceCounting.adviceBudget
