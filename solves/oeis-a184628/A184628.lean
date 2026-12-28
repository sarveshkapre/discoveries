import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reciprocals of fractional parts of fourth roots

Clark Kimberling's [A184628](https://oeis.org/A184628). The bound in
`reciprocal_estimate` works for every positive real increment. For
related special cases, see Bruno Berselli's A184536 and A184537 comments
and Robert Israel's estimate in A184634.
-/

namespace QuarticGap

/-- The positive fourth root when the argument is positive. -/
noncomputable def fourthRoot (x : ℝ) : ℝ := x ^ (4⁻¹ : ℝ)

private theorem fourthRoot_pow {x : ℝ} (hx : 0 ≤ x) : fourthRoot x ^ 4 = x := by
  simpa [fourthRoot] using Real.rpow_inv_natCast_pow hx (by decide : 4 ≠ (0 : ℕ))

/-- The excess over the linear approximation is strictly between 0 and `3 / (2x)`. -/
theorem reciprocal_estimate {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    4 * x ^ 3 / h < 1 / (fourthRoot (x ^ 4 + h) - x) ∧
    1 / (fourthRoot (x ^ 4 + h) - x) < 4 * x ^ 3 / h + 3 / (2 * x) := by
  let d := fourthRoot (x ^ 4 + h) - x
  have hr : 0 ≤ fourthRoot (x ^ 4 + h) := Real.rpow_nonneg (by positivity) _
  have hp := fourthRoot_pow (show 0 ≤ x ^ 4 + h by positivity)
  have hd : 0 < d := by
    apply sub_pos.mpr
    exact lt_of_pow_lt_pow_left₀ 4 hr (hp.symm ▸ lt_add_of_pos_right _ hh)
  have e : h = d * (4 * x ^ 3 + 6 * x ^ 2 * d + 4 * x * d ^ 2 + d ^ 3) := by
    dsimp [d]
    linarith only [hp]
  have excess : 1 / d - 4 * x ^ 3 / h =
      (6 * x ^ 2 + 4 * x * d + d ^ 2) / (4 * x ^ 3 + 6 * x ^ 2 * d + 4 * x * d ^ 2 + d ^ 3) := by
    rw [e]
    field_simp
    ring
  constructor
  · apply sub_pos.mp
    rw [excess]
    positivity
  · rw [← sub_lt_iff_lt_add', excess, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith only [show 0 < 10 * x ^ 2 * d + 10 * x * d ^ 2 + 3 * d ^ 3 by positivity]

/-- Once the main term is a positive integer and `n ≥ 2`, the error
is less than one. The root itself then has integer part `n`. -/
theorem integral_main_term {n m : ℕ} {h : ℝ} (hn : 2 ≤ n) (hm : 1 ≤ m) (hh : 0 < h)
    (he : 4 * (n : ℝ) ^ 3 / h = m) :
    ⌊1 / Int.fract (fourthRoot ((n : ℝ) ^ 4 + h))⌋ = (m : ℤ) := by
  have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast hm
  have hn₀ : (0 : ℝ) < n := by linarith
  obtain ⟨lo, hi⟩ := reciprocal_estimate hn₀ hh
  rw [he] at lo hi
  let r := fourthRoot ((n : ℝ) ^ 4 + h)
  have hd : 0 < r - n := one_div_pos.mp (by linarith : 0 < 1 / (r - n))
  have hr : ⌊r⌋ = (n : ℤ) := by
    have : r - n < 1 := by
      simpa using (lt_div_iff₀ hd).mp (lt_of_le_of_lt hm' lo)
    rw [Int.floor_eq_iff]
    push_cast
    exact ⟨(sub_pos.mp hd).le, by linarith⟩
  rw [Int.fract, hr, Int.floor_eq_iff]
  push_cast
  exact ⟨lo.le, hi.trans (by gcongr; rw [div_lt_iff₀ (by positivity)]; linarith)⟩

/-- A184628 with its original floor and real fractional part. -/
noncomputable def a (n : ℕ) : ℤ := ⌊1 / Int.fract (fourthRoot ((n : ℝ) ^ 4 + 4))⌋

theorem cube (n : ℕ) (hn : 2 ≤ n) : a n = (n : ℤ) ^ 3 := by
  have h : 1 ≤ n ^ 3 := Nat.one_le_pow _ n (by omega)
  simpa [a] using integral_main_term hn h (by norm_num : (0 : ℝ) < 4) (by push_cast; ring)

/-- Index 1 is exceptional, and is not part of the cubic tail. -/
theorem first : a 1 = 2 := by
  have h := fourthRoot_pow (by norm_num : (0 : ℝ) ≤ 5)
  have hn : 0 ≤ fourthRoot 5 := Real.rpow_nonneg (by norm_num) _
  have lo : 4 / 3 < fourthRoot 5 := lt_of_pow_lt_pow_left₀ 4 hn (by rw [h]; norm_num)
  have hi : fourthRoot 5 < 3 / 2 := lt_of_pow_lt_pow_left₀ 4 (by norm_num) (by rw [h]; norm_num)
  have hr : ⌊fourthRoot 5⌋ = 1 := by
    rw [Int.floor_eq_iff]
    norm_num
    constructor <;> linarith
  norm_num [a, Int.fract, hr, Int.floor_eq_iff]
  rw [← one_div]
  constructor
  · rw [le_div_iff₀ (by linarith)]
    linarith
  · rw [div_lt_iff₀ (by linarith)]
    linarith

/-- The stated recurrence at every index from 6 on. -/
theorem recurrence (n : ℕ) (hn : 6 ≤ n) :
    a n = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4) := by
  simp only [cube _ (by omega : 2 ≤ n), cube _ (by omega : 2 ≤ n - 1),
    cube _ (by omega : 2 ≤ n - 2), cube _ (by omega : 2 ≤ n - 3),
    cube _ (by omega : 2 ≤ n - 4)]
  repeat rw [Nat.cast_sub (by omega)]
  norm_num
  ring

end QuarticGap
