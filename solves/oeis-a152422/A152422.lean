import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fractional parts of powers of 1 + √3 (A152422)

An integer trace identifies the fractional part at each positive exponent.
First prove the two generating functions for any pair of real roots with
a negative second root of magnitude strictly between zero and one.
-/

namespace FractionalPowers

open Real

/-- The two roots are u and -r, with integral sum and product. -/
def Quadratic (u r : ℝ) : Prop :=
  0 < r ∧ r < 1 ∧ ∃ p q : ℤ, u - r = p ∧ u * r = q

variable {u r x : ℝ}

private lemma integral_trace (h : Quadratic u r) (n : ℕ) :
    ∃ t : ℤ, u ^ n + (-r) ^ n = t := by
  obtain ⟨_, _, p, q, hp, hq⟩ := h
  induction n using Nat.twoStepInduction with
  | zero => exact ⟨2, by norm_num⟩
  | one => exact ⟨p, by simpa [sub_eq_add_neg] using hp⟩
  | more n h₀ h₁ =>
    obtain ⟨a, ha⟩ := h₀
    obtain ⟨b, hb⟩ := h₁
    refine ⟨p * b + q * a, ?_⟩
    push_cast
    rw [← hp, ← hq, ← ha, ← hb]
    ring

theorem odd_part (h : Quadratic u r) (n : ℕ) :
    Int.fract (u ^ (2 * n + 1)) = r ^ (2 * n + 1) := by
  obtain ⟨t, ht⟩ := integral_trace h (2 * n + 1)
  rw [(show Odd (2 * n + 1) from ⟨n, rfl⟩).neg_pow, ← sub_eq_add_neg] at ht
  exact Int.fract_eq_iff.mpr ⟨pow_nonneg h.1.le _, pow_lt_one₀ h.1.le h.2.1 (by omega), t, ht⟩

theorem even_part (h : Quadratic u r) (n : ℕ) :
    Int.fract (u ^ (2 * n + 2)) = 1 - r ^ (2 * n + 2) := by
  obtain ⟨t, ht⟩ := integral_trace h (2 * n + 2)
  rw [(show Even (2 * n + 2) from ⟨n + 1, by omega⟩).neg_pow] at ht
  refine Int.fract_eq_iff.mpr ⟨sub_nonneg.mpr (pow_lt_one₀ h.1.le h.2.1 (by omega)).le,
    sub_lt_self _ (pow_pos h.1 _), t - 1, ?_⟩
  push_cast
  linarith

private lemma geometric (hx : 0 ≤ x) (hx' : x < 1) (k : ℕ) :
    HasSum (fun n : ℕ => x ^ (2 * n + k)) (x ^ k / (1 - x ^ 2)) := by
  rw [div_eq_mul_inv]
  apply ((hasSum_geometric_of_lt_one (sq_nonneg x)
    (pow_lt_one₀ hx hx' (by decide))).mul_left (x ^ k)).congr_fun
  intro n
  rw [pow_add, pow_mul, mul_comm]

/-- Odd exponents admit the endpoint x = 1. -/
theorem odd_series (h : Quadratic u r) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    HasSum (fun n : ℕ => Int.fract (u ^ (2 * n + 1)) * x ^ (2 * n + 1))
      (r * x / (1 - (r * x) ^ 2)) := by
  have hg := geometric (mul_nonneg h.1.le hx)
    (mul_lt_one_of_nonneg_of_lt_one_left h.1.le h.2.1 hx') 1
  rw [pow_one] at hg
  exact hg.congr_fun fun n => by rw [odd_part h, mul_pow]

/-- Ordinary generating function, with the index shifted to begin at exponent one. -/
theorem series (h : Quadratic u r) (hx : 0 ≤ x) (hx' : x < 1) :
    HasSum (fun n : ℕ => Int.fract (u ^ (n + 1)) * x ^ (n + 1))
      (r * x / (1 - (r * x) ^ 2) +
        (x ^ 2 / (1 - x ^ 2) - (r * x) ^ 2 / (1 - (r * x) ^ 2))) := by
  refine HasSum.even_add_odd ?_ ?_
  · exact odd_series h hx hx'.le
  have hg := geometric (mul_nonneg h.1.le hx)
    (mul_lt_one_of_nonneg_of_lt_one_left h.1.le h.2.1 hx'.le) 2
  apply ((geometric hx hx' 2).sub hg).congr_fun
  intro n
  rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega, even_part h, mul_pow, sub_mul, one_mul]

noncomputable def z : ℝ := (√3 - 1) / 2

private lemma hanna_pair : Quadratic (1 / z) (√3 - 1) := by
  have h₁ : 1 < √(3 : ℝ) := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have h₂ : √(3 : ℝ) < 2 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hi : 1 / z = 1 + √3 := by
    unfold z
    rw [div_eq_iff (by linarith : (√(3 : ℝ) - 1) / 2 ≠ 0)]
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  rw [hi]
  refine ⟨by linarith, by linarith, 2, 2, ?_, ?_⟩
  · norm_num
    ring
  · push_cast
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

private lemma range_z : 0 < z ∧ z < 1 := by
  unfold z
  constructor <;> linarith [hanna_pair.1, hanna_pair.2.1]

private lemma simplify_radicals :
    (√3 - 1) * z / (1 - ((√3 - 1) * z) ^ 2) = √3 / 6 ∧
    (√3 - 1) / (1 - (√3 - 1) ^ 2) = (3 + √3) / 3 ∧
    z ^ 2 / (1 - z ^ 2) - ((√3 - 1) * z) ^ 2 / (1 - ((√3 - 1) * z) ^ 2) = z - √3 / 6 := by
  have hs := sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hr := hanna_pair.2.1
  have h₁ : 0 < 1 - z ^ 2 :=
    sub_pos.mpr (pow_lt_one₀ range_z.1.le range_z.2 (by decide))
  have h₂ : 0 < 1 - (√3 - 1) ^ 2 :=
    sub_pos.mpr (pow_lt_one₀ hanna_pair.1.le hr (by decide))
  have h₃ : 0 < 1 - ((√3 - 1) * z) ^ 2 := by
    apply sub_pos.mpr
    apply pow_lt_one₀ (mul_nonneg hanna_pair.1.le range_z.1.le) _ (by decide)
    exact mul_lt_one_of_nonneg_of_lt_one_left hanna_pair.1.le hr range_z.2.le
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_iff h₃.ne']
    unfold z
    field_simp
    grind
  · rw [div_eq_iff h₂.ne']
    field_simp
    grind
  · rw [div_sub_div _ _ h₁.ne' h₃.ne', div_eq_iff (mul_pos h₁ h₃).ne']
    unfold z
    field_simp
    grind

/-- Hanna's C.1. -/
theorem all_powers :
    HasSum (fun n : ℕ => Int.fract (1 / z ^ (n + 1)) * z ^ (n + 1)) z := by
  have h := series hanna_pair range_z.1.le range_z.2
  rw [simplify_radicals.1, simplify_radicals.2.2, add_sub_cancel] at h
  simpa only [div_pow, one_pow] using h

/-- Hanna's C.2, including both expressions for the sum. -/
theorem odd_weighted :
    HasSum (fun n : ℕ => Int.fract (1 / z ^ (2 * n + 1)) * z ^ (2 * n + 1)) (√3 / 6) ∧
    (1 / 2 : ℝ) * z / (1 - z) = √3 / 6 := by
  constructor
  · have h := odd_series hanna_pair range_z.1.le range_z.2.le
    rw [simplify_radicals.1] at h
    simpa only [div_pow, one_pow] using h
  · rw [div_eq_iff (sub_pos.mpr range_z.2).ne']
    unfold z
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Hanna's C.3. The unweighted odd series still converges geometrically. -/
theorem odd_unweighted :
    HasSum (fun n : ℕ => Int.fract (1 / z ^ (2 * n + 1))) ((3 + √3) / 3) ∧
    1 / (1 - z) = (3 + √3) / 3 := by
  constructor
  · have h := odd_series hanna_pair (by norm_num : (0 : ℝ) ≤ 1) le_rfl
    simp only [mul_one, one_pow, div_pow, simplify_radicals.2.1] at h
    exact h
  · rw [div_eq_iff (sub_pos.mpr range_z.2).ne']
    unfold z
    nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

end FractionalPowers
