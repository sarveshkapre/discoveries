import Mathlib.Tactic

namespace LinearBias

/-- Once each binary value has enough remaining positions, a random pair
has differing values with probability at least one sixteenth. -/
theorem swap_probability (m a b : ℚ) (hm : 0 < m)
    (ha : 3 * m / 16 ≤ a) (hb : 3 * m / 16 ≤ b) :
    1 / 16 ≤ 2 * a * b / (m * m) := by
  apply (le_div_iff₀ (mul_pos hm hm)).2
  have hprod := mul_le_mul ha hb (by positivity) (by linarith : 0 ≤ a)
  nlinarith

/-- The larger-field coefficient is at most one half when nonzero. -/
theorem draw_factor (p x : ℚ) (hp : 7 / 32 ≤ p) (hx : x ≤ 1 / 2) :
    (1 - p) + p * x ≤ 15 / 16 := by
  have aux : 0 ≤ p * (1 / 2 - x) :=
    mul_nonneg (by linarith) (by linarith)
  nlinarith

end LinearBias
