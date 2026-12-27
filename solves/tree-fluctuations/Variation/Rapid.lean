import Variation.PolynomialLoss
import Variation.Growth

/-!
# Both scores stay in the growth window with a superpolynomial error

The lower side uses the failure recursion. The upper side is a
high positive moment of the unrestricted optimum. The exponent
window is fixed before choosing the desired decay of its error.
-/

noncomputable section
namespace Variation
open Real Filter
open scoped Classical

def window (b d : ℝ) (n : ℕ) (t u : Tree) : Prop :=
  (n:ℝ)^b < R t u ∧ Graph.size t u < (n:ℝ)^d

private theorem outside {n : ℕ} (hn : 0 < n) (b d : ℝ) {p : ℝ} (hp : 0 < p) :
    1 - chance n (window b d n) ≤ loss ((n:ℝ)^b) n n +
      realMoment Graph.size p n / (n:ℝ)^(d*p) := by
  rw [chance,loss,realMoment,← pair.const hn hn (1:ℝ),← pair.sub,← pair.div,← pair.add]
  refine pair.mono fun t u _ _ => ?_
  have a : 0 ≤ Graph.size t u := (R_nonneg _ _).trans (Graph.lower _ _)
  have c : 0 ≤ Graph.size t u ^ p / (n:ℝ)^(d*p) := by positivity
  by_cases w : window b d n t u
  · rw [if_pos w,pair.const hn hn,sub_self]
    exact add_nonneg (lost_bounds _ _ _).1 c
  rw [if_neg w,sub_zero]
  by_cases h : R t u ≤ (n:ℝ)^b
  · rw [lost,if_pos h]
    exact le_add_of_nonneg_right c
  have high : (n:ℝ)^d ≤ Graph.size t u := le_of_not_gt fun k => w ⟨lt_of_not_ge h,k⟩
  refine le_trans ?_ (le_add_of_nonneg_left (lost_bounds _ _ _).1)
  rw [one_le_div (by positivity), rpow_mul (by positivity)]
  exact rpow_le_rpow (by positivity) high hp.le

theorem high_error {d : ℝ} (hd : γ < d) (L : ℝ) :
    ∃ p : ℝ, 0 < p ∧ ∀ᶠ n : ℕ in atTop,
      realMoment Graph.size p n / (n:ℝ)^(d*p) ≤ (n:ℝ)^(-L) := by
  obtain ⟨p,e⟩ := exists_gt (max 0 (L/(d-γ)))
  obtain ⟨hp,h⟩ := max_lt_iff.mp e
  rw [div_lt_iff₀ (sub_pos.mpr hd)] at h
  obtain ⟨C,c,g⟩ := moment_bound (fun t u => (R_nonneg _ _).trans (Graph.lower t u)) Graph.higher hp
  refine ⟨p,hp,?_⟩
  have y : γ*p < -L + d*p := by linarith
  filter_upwards [g,absorb y c,eventually_gt_atTop 0] with n a b hn
  rw [div_le_iff₀ (by positivity),← rpow_add (by positivity)]
  exact a.trans b

/-- The complement of a fixed power window has probability decaying
faster than any power. Order n includes the original root. -/
theorem rapid_window {b d : ℝ} (hb : b < γ) (hd : γ < d) (L : ℝ) :
    ∀ᶠ n : ℕ in atTop, 1 - chance n (window b d n) ≤ (n:ℝ)^(-L) := by
  obtain ⟨p,hp,h⟩ := high_error hd (L+1)
  filter_upwards [low_error hb (L+1),h,
    absorb (show -(L+1) < -L by linarith) (by norm_num : (0:ℝ)<2),
    eventually_gt_atTop 0] with n a c w pos
  exact (outside pos b d hp).trans ((add_le_add a c).trans ((two_mul _).ge.trans w))

end Variation
