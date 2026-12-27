import Growth.GammaTail
import Mathlib.Probability.Distributions.Exponential
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.HasLaw

/-!
# A single exponential clock

Multiplying the exponential density by a power shifts the shape of
a gamma density. Multiplication by a discount changes its rate.
This proves the mean, variance and birth transform in one calculation.
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal
noncomputable section
namespace PA.Clock

variable {r s : ℝ}

private theorem change_density (hr : 0 < r) (h : 0 < r+s) (n : ℕ) (x : ℝ) :
    (gammaPDF 1 r x).toReal • (x^n * exp (-(s*x))) =
      (r * n.factorial / (r+s)^(n+1)) * gammaPDFReal (n+1) (r+s) x := by
  by_cases hx : 0 ≤ x
  · rw [gammaPDF, ENNReal.toReal_ofReal (gammaPDFReal_nonneg one_pos hr x),
      smul_eq_mul, gammaPDFReal, gammaPDFReal, if_pos hx, if_pos hx, Gamma_one,
      Real.Gamma_nat_eq_factorial, add_sub_cancel_right, rpow_natCast,
      ← Nat.cast_add_one, rpow_natCast, sub_self, rpow_zero, rpow_one]
    have hd : exp (-((r+s)*x)) = exp (-(r*x)) * exp (-(s*x)) := by
      rw [← exp_add]
      congr 1
      ring
    rw [hd]
    have hf : (0:ℝ) < n.factorial := by positivity
    field_simp
  · simp [gammaPDF, gammaPDFReal, hx]

/-- All derivatives of the Laplace transform, as moment identities. -/
theorem exp_integral (hr : 0 < r) (h : 0 < r+s) (n : ℕ) :
    (∫ x, x^n * exp (-(s*x)) ∂expMeasure r) = r * n.factorial / (r+s)^(n+1) := by
  have hm : Measurable (gammaPDF 1 r) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  rw [expMeasure, gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [change_density hr h]
  rw [integral_const_mul, Thinning.integral_pdf (by positivity) h, mul_one]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z : Ω → ℝ}

theorem discount (hz : HasLaw Z (expMeasure r) μ) (hr : 0 < r) (hs : 0 ≤ s) :
    (∫ ω, exp (-(s*Z ω)) ∂μ) = r / (r+s) := by
  refine (hz.integral_comp (f := fun x => exp (-(s*x)))
    (by fun_prop)).trans ?_
  simpa using exp_integral hr (add_pos_of_pos_of_nonneg hr hs) 0

theorem exp_mean (hz : HasLaw Z (expMeasure r) μ) (hr : 0 < r) :
    (∫ ω, Z ω ∂μ) = r⁻¹ := by
  rw [hz.integral_eq]
  have h := exp_integral hr (s := 0) (by simpa) 1
  simp at h
  rw [h]
  field_simp

theorem exp_second (hz : HasLaw Z (expMeasure r) μ) (hr : 0 < r) :
    (∫ ω, Z ω ^ 2 ∂μ) = 2 / r^2 := by
  refine (hz.integral_comp (f := fun x => x^2) (by fun_prop)).trans ?_
  have h := exp_integral hr (s := 0) (by simpa) 2
  norm_num [Nat.factorial] at h
  rw [h]
  field_simp

theorem exp_memLp (hz : HasLaw Z (expMeasure r) μ) (hr : 0 < r) : MemLp Z 2 μ := by
  apply (memLp_two_iff_integrable_sq hz.aemeasurable.aestronglyMeasurable).mpr
  by_contra h
  exact (by positivity : 0 < 2/r^2).ne' ((exp_second hz hr).symm.trans (integral_undef h))

theorem exp_variance [IsProbabilityMeasure μ] (hz : HasLaw Z (expMeasure r) μ) (hr : 0 < r) :
    variance Z μ = 1 / r^2 := by
  rw [variance_eq_sub (exp_memLp hz hr), exp_mean hz hr]
  simp only [Pi.pow_apply, exp_second hz hr]
  field_simp
  ring

end PA.Clock
