import Variation.Rooted
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# A supporting line for the power function

At slope (q+1) z^q the tangent provides both the weighted charge
inequality and Jensen's inequality for uniform pairs of histories.
-/

noncomputable section
namespace Variation

theorem tangent {x z : ℝ} (hx : 0 ≤ x) (hz : 0 < z) (q : ℕ) :
    ((q:ℝ)+1)*z^q*x ≤ x^(q+1) + q*z^(q+1) := by
  have h : -1 ≤ x/z-1 := by linarith [div_nonneg hx hz.le]
  have e := one_add_mul_self_le_rpow_one_add h (by simp : (1:ℝ) ≤ ((q+1:ℕ):ℝ))
  rw [add_sub_cancel, Real.rpow_natCast, div_pow, Nat.cast_succ, le_div_iff₀ (by positivity)] at e
  rw [pow_succ z] at e ⊢
  field_simp at e
  linarith

/-- The charge c pays for x units of score. -/
theorem charged {x z c : ℝ} (hx : 0 ≤ x) (hz : 0 < z) (hc : 0 < c) (q : ℕ) :
    ((q:ℝ)+1)*z^q*x ≤ x^(q+1)/c^q + q*z^(q+1)*c := by
  have h := mul_le_mul_of_nonneg_right (tangent (div_nonneg hx hc.le) hz q) hc.le
  rw [add_mul _ _ c,mul_assoc _ (x/c),div_mul_cancel₀ _ hc.ne',div_pow,
    pow_succ c,div_mul_eq_div_div,div_mul_cancel₀ _ hc.ne'] at h
  exact h

theorem pair_power {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {f : Tree → Tree → ℝ}
    (hf : ∀ t u, 0 ≤ f t u) (q : ℕ) :
    (pair n m f)^(q+1) ≤ pair n m (fun t u => f t u ^ (q+1)) := by
  rcases (pair.nonneg (n := n) (m := m) (f := f) (fun t u _ _ => hf t u)).eq_or_lt with e | p
  · rw [← e, zero_pow (Nat.succ_ne_zero q)]
    exact pair.nonneg fun t u _ _ => pow_nonneg (hf t u) _
  have g := pair.mono (n := n) (m := m) (fun t u _ _ => tangent (hf t u) p q)
  rw [pair.mul,pair.add,pair.const hn hm,pow_succ (pair n m f)] at g
  rw [pow_succ (pair n m f)]
  linarith only [g]

end Variation
