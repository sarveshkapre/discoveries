import Mathlib

open scoped BigOperators

namespace HistogramBound

theorem geometricMass (k : ℕ) :
    (∑ j ∈ Finset.range k, (1 / 3 : ℝ) ^ (j + 1)) =
      (1 - (1 / 3 : ℝ) ^ k) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ]
      ring

theorem truncationBudget (n N k : ℕ) (hn : 0 < n) (hN : N ≤ n) :
    (∑ j ∈ Finset.range k, (N.choose (j + 1) : ℝ) *
      (1 / (3 * (n : ℝ))) ^ (j + 1)) ≤ 1 / 2 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hscale : (n : ℝ) * (1 / (3 * (n : ℝ))) = 1 / 3 := by
    field_simp
  calc
    _ ≤ ∑ j ∈ Finset.range k, (1 / 3 : ℝ) ^ (j + 1) := by
      apply Finset.sum_le_sum
      intro j _
      have hchoose : (N.choose (j + 1) : ℝ) ≤ (n : ℝ) ^ (j + 1) := by
        exact_mod_cast (Nat.choose_le_pow N (j + 1)).trans (Nat.pow_le_pow_left hN _)
      calc
        _ ≤ (n : ℝ) ^ (j + 1) * (1 / (3 * (n : ℝ))) ^ (j + 1) :=
          mul_le_mul_of_nonneg_right hchoose (by positivity)
        _ = (1 / 3 : ℝ) ^ (j + 1) := by rw [← mul_pow, hscale]
    _ ≤ _ := by
      rw [geometricMass]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3) k]

theorem stableFactor {R : Type*} [SeminormedRing R] (f q : R)
    (hq : ‖q - 1‖ ≤ 1 / 2) : ‖f‖ ≤ 2 * ‖f * q‖ := by
  have hsplit : f * q - f * (q - 1) = f := by
    rw [mul_sub, mul_one, sub_sub_cancel]
  have hf := calc
    ‖f‖ = ‖f * q - f * (q - 1)‖ := by rw [hsplit]
    _ ≤ ‖f * q‖ + ‖f * (q - 1)‖ := norm_sub_le _ _
    _ ≤ ‖f * q‖ + ‖f‖ * ‖q - 1‖ := add_le_add (le_refl _) (norm_mul_le _ _)
  linarith [mul_le_mul_of_nonneg_left hq (norm_nonneg f)]

theorem replyRange {I Response : Type*} [Fintype I] [Fintype Response]
    (encode : (I → Bool) → Response) (decode : Response → I → Bool)
    (h : Function.LeftInverse decode encode) :
    2 ^ Fintype.card I ≤ Fintype.card Response := by
  classical
  simpa using Fintype.card_le_of_injective encode h.injective

theorem scaleDistance (C t delta eps normF normProduct : ℝ) (k : ℕ)
    (hC : 0 ≤ C) (degree : 2 * t ^ k * delta ≤ normF)
    (factor : normF ≤ 2 * normProduct) (observed : C * normProduct ≤ eps) :
    C * t ^ k * delta ≤ eps := by
  have h := mul_le_mul_of_nonneg_left (degree.trans factor) hC
  nlinarith

end HistogramBound

#print axioms HistogramBound.truncationBudget
#print axioms HistogramBound.stableFactor
#print axioms HistogramBound.replyRange
#print axioms HistogramBound.scaleDistance
