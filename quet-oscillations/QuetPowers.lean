module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import QuetBlock
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-!
# The effect of a Quet block on a power

First compare the partial sum of a real power with its integral. Then
move the upper endpoint from p to √(2n). Both costs are uniform in
the exponent, all the way down to 1.
-/

namespace Quet
open Finset Real

noncomputable section

/-- The transfer multiplies a power by this factor before the change of scale. -/
def response (s : ℝ) : ℝ := 1 / (s + 1) - 1 / 2

/-- The next exponent after a summation and a square-root change of variable. -/
def lowerOrder (s : ℝ) : ℝ := (s + 1) / 2

lemma response_range {s : ℝ} (hs : 1 < s) (ht : s ≤ 3 / 2) :
    -(1 / 10) ≤ response s ∧ response s < 0 := by
  have h : 0 < s + 1 := by linarith
  unfold response
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ h]
    linarith
  · rw [sub_neg, div_lt_iff₀ h]
    linarith

/-- Both endpoint sums for x^s differ from the integral by at most the end value. -/
lemma partialSum_rpow_bound {s : ℝ} (hs : 0 < s) (p : ℕ) :
    |partialSum (fun i => (i : ℝ) ^ s) p - (p : ℝ) ^ (s + 1) / (s + 1)| ≤ (p : ℝ) ^ s := by
  let f (x : ℝ) := x ^ s
  have h : MonotoneOn f (Set.Icc 0 (0 + (p : ℝ))) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow hx.1 hxy hs.le
  have hu := h.integral_le_sum
  have hl := h.sum_le_integral
  have hint : (∫ x in (0 : ℝ)..p, x ^ s) = (p : ℝ) ^ (s + 1) / (s + 1) := by
    rw [integral_rpow (Or.inl (by linarith : -1 < s)), zero_rpow (by linarith), sub_zero]
  simp only [zero_add, f, hint] at hu hl
  have he := sum_range_succ' (fun i : ℕ => (i : ℝ) ^ s) p
  rw [sum_range_succ, Nat.cast_zero, zero_rpow hs.ne', add_zero] at he
  unfold partialSum
  rw [abs_le]
  constructor <;> linarith [Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) p) s]

private lemma rpow_change_le {x y b s : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ b) :
    y ^ (s + 1) - x ^ (s + 1) ≤ (y - x) * b ^ s * (s + 1) := by
  have hc := Real.continuous_rpow_const hs.le
  have h : (∫ t in x..y, t ^ s) ≤ ∫ _ in x..y, b ^ s :=
    intervalIntegral.integral_mono_on hxy (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) fun t ht =>
        Real.rpow_le_rpow (hx.trans ht.1) (ht.2.trans hy) hs.le
  rwa [integral_rpow (Or.inl (by linarith : -1 < s)), intervalIntegral.integral_const,
    smul_eq_mul, div_le_iff₀ (by linarith : 0 < s + 1)] at h

lemma rpow_change_bound {x y b s : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxb : x ≤ b) (hyb : y ≤ b) :
    |x ^ (s + 1) - y ^ (s + 1)| ≤ |x - y| * b ^ s * (s + 1) := by
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy h (by linarith : 0 ≤ s + 1))),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact rpow_change_le hs hy h hxb
  · rw [abs_sub_comm, abs_sub_comm x y, abs_of_nonneg
      (sub_nonneg.mpr (Real.rpow_le_rpow hx h (by linarith : 0 ≤ s + 1))),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact rpow_change_le hs hx h hyb

lemma three_halves_eq (x : ℝ) (hx : 0 ≤ x) : x ^ (3 / 2 : ℝ) = x * √x := by
  rcases hx.eq_or_lt with h | h
  · subst x
    rw [zero_rpow (by norm_num), zero_mul]
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h, rpow_one, sqrt_eq_rpow]

lemma root_rpow (n : ℕ) (s : ℝ) :
    root n ^ (s + 1) = (2 : ℝ) ^ lowerOrder s * (n : ℝ) ^ lowerOrder s := by
  rw [root, sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    show 1 / 2 * (s + 1) = lowerOrder s by unfold lowerOrder; ring,
    mul_rpow (by norm_num) (by positivity)]

/-- Subtraction commutes with the block operator. -/
lemma transfer_sub (f g : ℕ → ℝ) (p : ℕ) :
    transfer (fun i => f i - g i) p = transfer f p - transfer g p := by
  unfold transfer partialSum
  rw [sum_sub_distrib]
  ring

lemma transfer_smul (c : ℝ) (f : ℕ → ℝ) (p : ℕ) :
    transfer (fun i => c * f i) p = c * transfer f p := by
  unfold transfer partialSum
  rw [← Finset.mul_sum]
  ring

/-- The estimate does not deteriorate as s decreases to one. -/
theorem Block.power_error {n p j : ℕ} (h : Block n p j) {s : ℝ}
    (hs : 1 < s) (ht : s ≤ 3 / 2) :
    |transfer (fun i => (i : ℝ) ^ s) p -
      response s * (2 : ℝ) ^ lowerOrder s * (n : ℝ) ^ lowerOrder s| ≤ 100 * (n : ℝ) := by
  have hp := h.one_le
  have hp' : 0 < (p : ℝ) := by linarith
  have hs' : 0 < s := by linarith
  have h2 : (2 * (p : ℝ)) ^ s ≤ 4 * (p * √p) := by
    rw [Real.mul_rpow (by norm_num) hp'.le]
    refine mul_le_mul ?_ ?_ (by positivity) (by norm_num)
    · exact (Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
        (show s ≤ (2 : ℝ) by linarith)).trans (by norm_num)
    · exact (Real.rpow_le_rpow_of_exponent_le hp ht).trans_eq (three_halves_eq _ hp'.le)
  have he : |(p : ℝ) ^ (s + 1) - root n ^ (s + 1)| ≤ 84 * (p : ℝ) ^ 2 := by
    calc
      _ ≤ |(p : ℝ) - root n| * (2 * (p : ℝ)) ^ s * (s + 1) :=
        rpow_change_bound hs' hp'.le (root_nonneg n) (by linarith) h.root_le
      _ ≤ 7 * √(p : ℝ) * (4 * (p * √p)) * 3 :=
        mul_le_mul (mul_le_mul h.index_error h2 (by positivity) (by positivity))
          (by linarith) (by positivity) (by positivity)
      _ = 84 * (p : ℝ) ^ 2 := by
        linear_combination (84 * (p : ℝ)) * Real.sq_sqrt hp'.le
  have hr : |response s| ≤ 1 / 10 := by
    obtain ⟨hl, hu⟩ := response_range hs ht
    rw [abs_of_neg hu]
    linarith
  have ha : (p : ℝ) ^ s ≤ (p : ℝ) ^ 2 :=
    (Real.rpow_le_rpow_of_exponent_le hp (show s ≤ (2 : ℝ) by linarith)).trans_eq
      (Real.rpow_two _)
  rw [mul_assoc (response s), ← root_rpow n s]
  have hi : transfer (fun i => (i : ℝ) ^ s) p - response s * root n ^ (s + 1) =
      (partialSum (fun i => (i : ℝ) ^ s) p - (p : ℝ) ^ (s + 1) / (s + 1)) +
      response s * ((p : ℝ) ^ (s + 1) - root n ^ (s + 1)) := by
    unfold transfer response
    rw [Real.rpow_add_one hp'.ne']
    ring
  rw [hi]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add ((partialSum_rpow_bound hs' p).trans ha)
    (mul_le_mul hr he (by positivity) (by norm_num))).trans ?_
  linarith [h.index_sq]

end
end Quet
