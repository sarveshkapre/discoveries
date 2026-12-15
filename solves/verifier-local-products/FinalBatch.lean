import AnalyticCore

/-! A finite last-batch transfer. The functions 'block' are products
    normalized by their expectations. Their mean bounds are inputs, supplied
    in the paper by functional BKR. Zero joint scores incur no condition. -/

open Finset

namespace MerkleROM

theorem normalised_am {I : Type*} [Fintype I] (w f : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hnorm : ∑ i, w i = 1)
    {g : ℝ} (hg : 0 < g) (hf : ∀ i, 0 < f i)
    (hlog : Real.log g ≤ ∑ i, w i * Real.log (f i)) :
    g ≤ ∑ i, w i * f i := by
  have hp : ∀ i, w i * Real.log (f i) - w i * Real.log g ≤
      w i * f i / g - w i := by
    intro i
    have h := Real.log_le_sub_one_of_pos (div_pos (hf i) hg)
    rw [Real.log_div (hf i).ne' hg.ne'] at h
    rw [← mul_sub, mul_div_assoc, ← mul_sub_one]
    exact mul_le_mul_of_nonneg_left h (hw i)
  have ht := sum_le_sum (fun i (_ : i ∈ univ) => hp i)
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, hnorm, one_mul, ← sum_div] at ht
  rw [← one_le_div hg]
  linarith only [ht, hlog]

theorem batch_transfer {Ω I : Type*} [Fintype Ω] [Fintype I]
    (p : Ω → ℝ) (w : I → ℝ) (score : Ω → ℝ) (block : Ω → I → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i = 1)
    (hn : ∀ y i, 0 ≤ block y i)
    (hb : ∀ y, 0 < score y → ∀ i, 0 < block y i)
    (hm : ∀ i, ∑ y, p y * block y i ≤ 1)
    (hs : ∀ y, 0 < score y → Real.log (score y) ≤ ∑ i, w i * Real.log (block y i)) :
    ∑ y, p y * score y ≤ 1 := by
  have step (y : Ω) : score y ≤ ∑ i, w i * block y i := by
    by_cases h : 0 < score y
    · exact normalised_am w (block y) hw hw1 h (hb y h) (hs y h)
    · exact (le_of_not_gt h).trans (sum_nonneg fun i _ => mul_nonneg (hw i) (hn y i))
  calc
    _ ≤ ∑ y, p y * (∑ i, w i * block y i) :=
      sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (step y) (hp y)
    _ = ∑ i, w i * (∑ y, p y * block y i) := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro y _
      ring
    _ ≤ ∑ i, w i := sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_left (hm i) (hw i)).trans_eq (mul_one _)
    _ = 1 := hw1

#print axioms normalised_am
#print axioms batch_transfer

end MerkleROM
