import Mathlib.Probability.Distributions.Gamma
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A square-integrable bound for the inverse gamma tail

For a unit-rate gamma variable of shape `a > 0`, consider the chance of
exceeding `x/3`. On the interval from `x/3+1` to `x/3+2` (with negative
`x` replaced by zero), the power in the density is at least `1/t`.
The elementary inequality `t ≤ 4 exp(t/4)` gives a uniform envelope.
Squaring it changes the gamma rate from one to one sixth.
-/

noncomputable section
open Real MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PA.Thinning

variable {a r : ℝ}

/-- The real-valued gamma density integrates to one. -/
theorem integral_pdf (ha : 0 < a) (hr : 0 < r) :
    (∫ x, gammaPDFReal a r x) = 1 := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (gammaPDFReal_nonneg ha hr))
    (stronglyMeasurable_gammaPDFReal a r).aestronglyMeasurable]
  change (∫⁻ x, gammaPDF a r x).toReal = 1
  rw [lintegral_gammaPDF_eq_one ha hr, ENNReal.toReal_one]

private theorem mass (ha : 0 < a) (hr : 0 < r) {s : Set ℝ} (hs : MeasurableSet s) :
    (gammaMeasure a r).real s = ∫ x in s, gammaPDFReal a r x := by
  rw [gammaMeasure, measureReal_def, withDensity_apply _ hs]
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ (gammaPDFReal_nonneg ha hr))
    (stronglyMeasurable_gammaPDFReal a r).aestronglyMeasurable).symm

/-- Price for conditioning the original intensity to dominate a one-third
thinning. The formula holds even off the support of the gamma law. -/
def price (a x : ℝ) : ℝ := 4 * Gamma a * exp (5 / 4 * (max x 0 / 3 + 2))

theorem price_pos (ha : 0 < a) (x : ℝ) : 0 < price a x := by
  unfold price
  positivity

private theorem exp_absorbs_power (ha : 0 < a) {t : ℝ} (ht : 1 ≤ t) :
    1 ≤ 4 * exp (t/4) * t ^ (a - 1) := by
  have ht' : 0 < t := zero_lt_one.trans_le ht
  have he : t ≤ 4 * exp (t/4) := by linarith only [add_one_le_exp (t/4)]
  have hx : t⁻¹ ≤ t ^ (a - 1) := by
    rw [← rpow_neg_one]
    exact rpow_le_rpow_of_exponent_le ht (by linarith)
  calc
    1 = t * t⁻¹ := (mul_inv_cancel₀ ht'.ne').symm
    _ ≤ _ := mul_le_mul he hx (by positivity) (by positivity)

theorem price_density (ha : 0 < a) (x : ℝ) {t : ℝ}
    (ht : t ∈ Icc (max x 0 / 3 + 1) (max x 0 / 3 + 2)) :
    1 ≤ price a x * gammaPDFReal a 1 t := by
  have ht₀ : 1 ≤ t := by linarith only [ht.1, le_max_right x 0]
  have hg := Gamma_pos_of_pos ha
  have ht' := zero_le_one.trans ht₀
  rw [gammaPDFReal, if_pos ht', one_rpow, one_mul, price]
  calc
    1 ≤ 4 * exp (t/4) * t ^ (a - 1) := exp_absorbs_power ha ht₀
    _ ≤ 4 * exp (5/4 * (max x 0 / 3 + 2) + -t) * t ^ (a - 1) := by
      gcongr
      linarith only [ht.2]
    _ = _ := by
      rw [Real.exp_add]
      field_simp


/-- The probability of the upper ray cancels the price. -/
theorem one_le_price_tail (ha : 0 < a) (x : ℝ) :
    1 ≤ price a x * (gammaMeasure a 1).real (Ici (x/3)) := by
  let l := max x 0 / 3 + 1
  let u := max x 0 / 3 + 2
  have hu : u - l = 1 := by dsimp [u, l]; ring
  have hμ : IsProbabilityMeasure (gammaMeasure a 1) :=
    isProbabilityMeasure_gammaMeasure ha one_pos
  have integrable := integrable_of_integral_eq_one (integral_pdf ha one_pos)
  have ht : Icc l u ⊆ Ici (x/3) := by
    intro t h
    exact le_trans (by dsimp [l]; linarith only [le_max_left x 0] : x/3 ≤ l) h.1
  calc
    1 = ∫ _t in Icc l u, (1:ℝ) := by
      rw [setIntegral_const, volume_real_Icc, hu, max_eq_left zero_le_one, one_smul]
    _ ≤ ∫ t in Icc l u, price a x * gammaPDFReal a 1 t := by
      apply setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
        (integrable.const_mul _).integrableOn measurableSet_Icc
      exact fun _ h => price_density ha x h
    _ = price a x * (gammaMeasure a 1).real (Icc l u) := by
      rw [integral_const_mul, mass ha one_pos measurableSet_Icc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (measureReal_mono ht) (price_pos ha x).le

/-- A finite, shape-dependent constant. It does not depend on the
budget, the generation or the increasing function being thinned. -/
def second (a : ℝ) : ℝ := (4 * Gamma a)^2 * exp 5 * (6:ℝ)^a

theorem second_pos (ha : 0 < a) : 0 < second a := by
  unfold second
  positivity

private theorem change_rate (ha : 0 < a) (x : ℝ) :
    (gammaPDF a 1 x).toReal • price a x ^ 2 =
      second a * gammaPDFReal a (1/6) x := by
  by_cases hx : 0 ≤ x
  · have cancel : (6:ℝ)^a * ((1:ℝ)/6)^a = 1 := by
      rw [← Real.mul_rpow (by norm_num) (by norm_num), show (6:ℝ)*(1/6) = 1 by norm_num,
        Real.one_rpow]
    have tilt : exp (-x) * exp (5/4 * (x/3+2)) ^ 2 = exp 5 * exp (-(1/6*x)) := by
      rw [← exp_nat_mul, ← exp_add, ← exp_add]
      congr 1
      push_cast
      ring
    rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg ha one_pos x), smul_eq_mul,
      gammaPDFReal, gammaPDFReal, if_pos hx, if_pos hx, one_mul, one_rpow, price, second,
      max_eq_left hx, mul_pow]
    calc
      _ = (4 * Gamma a)^2 * (1 / Gamma a) * x^(a-1) *
          (exp (-x) * exp (5/4 * (x/3+2)) ^ 2) := by ring
      _ = _ := by
        rw [tilt]
        linear_combination -((4 * Gamma a)^2 * (1 / Gamma a) * x^(a-1) *
          (exp 5 * exp (-(1/6*x)))) * cancel
  · simp [gammaPDF, gammaPDFReal, hx]

/-- Exact second moment of the envelope under the unit-rate law. -/
theorem integral_price_sq (ha : 0 < a) :
    ∫ x, price a x ^ 2 ∂gammaMeasure a 1 = second a := by
  have hm : Measurable (gammaPDF a 1) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [change_rate ha]
  rw [integral_const_mul, integral_pdf ha (by norm_num), mul_one]

theorem integrable_price_sq (ha : 0 < a) :
    Integrable (fun x => price a x ^ 2) (gammaMeasure a 1) := by
  by_contra h
  exact (second_pos ha).ne' ((integral_price_sq ha).symm.trans (integral_undef h))

end PA.Thinning
