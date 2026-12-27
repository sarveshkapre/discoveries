import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absorbing a product of half moments

For a nonnegative random variable of mean at most one, the square of
its half moment costs one fewer power. A pointwise square proves this
without dividing by a moment, even if the variable vanishes. At order
`2(r+1)` this closes the induction directly at each depth.
-/

open MeasureTheory
noncomputable section

namespace PA.Moment

/-- At the threshold `a`, either factor can absorb the smaller one. -/
theorem split_power {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (n : ℕ) :
    a * x ^ n ≤ a ^ (n + 1) + x ^ (n + 1) := by
  rcases le_total x a with h | h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h n) ha
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_right h (pow_nonneg hx n)

/-- Complete a square, then spend a single high power. The test parameter
`m` is chosen only after taking expectations. -/
theorem square_test {x a : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (r : ℕ) (m : ℝ) :
    (a * (2*m)) * x ^ (r+1) ≤
      a*m^2 * x + a ^ (2*(r+1)) + x ^ (2*(r+1)) := by
  have sq := mul_nonneg (mul_nonneg ha hx) (sq_nonneg (x^r - m))
  have cut := split_power hx ha (2*r+1)
  rw [show 2*(r+1) = 2*r+1+1 by omega]
  refine le_trans (b := a*m^2*x + a * x^(2*r+1)) ?_ (by linarith only [cut])
  rw [pow_succ x r, pow_succ x (2*r), mul_comm 2 r, pow_mul]
  linarith only [sq]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Raw moments over the fixed probability space. -/
def moment (μ : Measure Ω) (X : Ω → ℝ) (p : ℕ) : ℝ :=
  ∫ ω, X ω ^ p ∂μ

/-- For `a ≥ 0`, mean at most one gives
`a (𝔼 X^(r+1))² ≤ a^(2r+2) + 𝔼 X^(2r+2)`. The coefficient can be
chosen after estimating the colour correlation. -/
theorem absorb {X : Ω → ℝ} {a : ℝ} (ha : 0 ≤ a) (r : ℕ)
    (hx : ∀ᵐ ω ∂μ, 0 ≤ X ω) (hx₁ : Integrable X μ)
    (hm : Integrable (fun ω => X ω ^ (r+1)) μ)
    (hp : Integrable (fun ω => X ω ^ (2*(r+1))) μ)
    (mean : (∫ ω, X ω ∂μ) ≤ 1) :
    a * moment μ X (r+1) ^ 2 ≤ a ^ (2*(r+1)) + moment μ X (2*(r+1)) := by
  let m := moment μ X (r+1)
  have bound : (∫ ω, (a*(2*m)) * X ω ^ (r+1) ∂μ) ≤
      ∫ ω, a*m^2*X ω + a^(2*(r+1)) + X ω^(2*(r+1)) ∂μ := by
    apply integral_mono_ae (hm.const_mul _) (((hx₁.const_mul _).add (integrable_const _)).add hp)
    filter_upwards [hx] with ω hw using square_test hw ha r m
  have hi : Integrable (fun ω => a*m^2*X ω + a^(2*(r+1))) μ :=
    (hx₁.const_mul _).add (integrable_const _)
  rw [integral_const_mul, integral_add hi hp,
    integral_add (hx₁.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at bound
  have small := mul_le_mul_of_nonneg_left mean (mul_nonneg ha (sq_nonneg m))
  dsimp only [m, moment] at bound small
  unfold moment
  linarith only [small, bound]

/-- Uniform bound with no finite height or time cutoff. The hypothesis
`step` is local: it only uses a bound for the preceding generation. -/
theorem uniform_bound {I : Type*} {a C : ℝ} (ha : 1 ≤ a) (hC : 0 ≤ C) (r : ℕ)
    (X : ℕ → I → Ω → ℝ)
    (nonneg : ∀ h t, ∀ᵐ ω ∂μ, 0 ≤ X h t ω)
    (finite : ∀ h t n, Integrable (fun ω => X h t ω ^ (n : ℕ)) μ)
    (mean : ∀ h t, (∫ ω, X h t ω ∂μ) ≤ 1)
    (initial : ∀ t, moment μ (X 0 t) (2*(r+1)) ≤ 1)
    (step : ∀ h (B : ℝ), a ≤ B → (∀ t, moment μ (X h t) (2*(r+1)) ≤ B) →
      ∀ t, moment μ (X (h+1) t) (2*(r+1)) ≤
        B / 2 + C * moment μ (X (h+1) t) (r+1) ^ 2) :
    ∀ h t, moment μ (X h t) (2*(r+1)) ≤ max a ((4*C) ^ (2*(r+1))) := by
  let B : ℝ := max a ((4*C) ^ (2*(r+1)))
  have hlo : a ≤ B := le_max_left _ _
  have hhi : (4*C) ^ (2*(r+1)) ≤ B := le_max_right _ _
  intro h
  induction h with
  | zero => exact fun t => (initial t).trans (ha.trans hlo)
  | succ h ih =>
    intro t
    have first : Integrable (X (h+1) t) μ := by simpa using finite (h+1) t 1
    have half := absorb (a := 4*C) (by positivity) r (nonneg (h+1) t) first
      (finite _ _ _) (finite _ _ _) (mean _ _)
    change moment μ (X (h+1) t) _ ≤ B
    linarith only [step h B hlo ih t, half, hhi]

end PA.Moment
