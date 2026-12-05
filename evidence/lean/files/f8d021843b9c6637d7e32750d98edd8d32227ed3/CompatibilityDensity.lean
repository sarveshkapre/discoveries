import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open scoped BigOperators

namespace CompatibilityDensity

/-- Squared magnitudes vary at most by the norm of the difference times
the sum of the magnitudes. -/
theorem squared_magnitude_difference (z t : ℂ) :
    |‖z‖ ^ 2 - ‖t‖ ^ 2| ≤ ‖z - t‖ * (‖z‖ + ‖t‖) := by
  calc
    |‖z‖ ^ 2 - ‖t‖ ^ 2| = |(‖z‖ - ‖t‖) * (‖z‖ + ‖t‖)| := by
      congr 1
      ring
    _ = |‖z‖ - ‖t‖| * (‖z‖ + ‖t‖) := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖z‖ + ‖t‖)]
    _ ≤ ‖z - t‖ * (‖z‖ + ‖t‖) :=
      mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le z t) (by positivity)

/-- Cauchy–Schwarz for the squared-density estimate under a finite joint law.
The two energy bounds are supplied by resampling and unit normalization. -/
theorem mixture_variation {ι : Type*} [Fintype ι] (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (z t : ι → ℂ) {δ : ℝ}
    (energy : ∑ i, w i * ‖z i - t i‖ ^ 2 ≤ 2 * δ)
    (mass : ∑ i, w i * (‖z i‖ + ‖t i‖) ^ 2 ≤ 4) :
    ∑ i, w i * |‖z i‖ ^ 2 - ‖t i‖ ^ 2| ≤ 2 * Real.sqrt (2 * δ) := by
  classical
  let a := fun i => Real.sqrt (w i) * ‖z i - t i‖
  let b := fun i => Real.sqrt (w i) * (‖z i‖ + ‖t i‖)
  have ha (i) : a i ^ 2 = w i * ‖z i - t i‖ ^ 2 := by
    rw [show a i = Real.sqrt (w i) * ‖z i - t i‖ from rfl, mul_pow,
      Real.sq_sqrt (hw i)]
  have hb (i) : b i ^ 2 = w i * (‖z i‖ + ‖t i‖) ^ 2 := by
    rw [show b i = Real.sqrt (w i) * (‖z i‖ + ‖t i‖) from rfl, mul_pow,
      Real.sq_sqrt (hw i)]
  have hab (i) : a i * b i = w i * (‖z i - t i‖ * (‖z i‖ + ‖t i‖)) := by
    dsimp [a, b]
    rw [show √(w i) * ‖z i - t i‖ * (√(w i) * (‖z i‖ + ‖t i‖)) =
      (√(w i)) ^ 2 * (‖z i - t i‖ * (‖z i‖ + ‖t i‖)) by ring,
      Real.sq_sqrt (hw i)]
  calc
    ∑ i, w i * |‖z i‖ ^ 2 - ‖t i‖ ^ 2| ≤ ∑ i, a i * b i := by
      apply Finset.sum_le_sum
      intro i _
      rw [hab]
      exact mul_le_mul_of_nonneg_left (squared_magnitude_difference _ _) (hw i)
    _ ≤ Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ a b
    _ ≤ Real.sqrt (2 * δ) * Real.sqrt 4 := by
      rw [show (∑ i, a i ^ 2) = ∑ i, w i * ‖z i - t i‖ ^ 2 by simp_rw [ha],
        show (∑ i, b i ^ 2) = ∑ i, w i * (‖z i‖ + ‖t i‖) ^ 2 by simp_rw [hb]]
      exact mul_le_mul (Real.sqrt_le_sqrt energy) (Real.sqrt_le_sqrt mass)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt (2 * δ) := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
        mul_comm]

/-- The selected inverse-polynomial threshold contradicts covariance two. -/
theorem threshold {d δ : ℝ} (hδ : 0 ≤ δ)
    (small : 131072 * d ^ 8 * δ ≤ 1)
    (covariance : 2 ≤ 256 * d ^ 4 * Real.sqrt (2 * δ)) : False := by
  have square := mul_le_mul covariance covariance (by norm_num : (0 : ℝ) ≤ 2)
    (by positivity : 0 ≤ 256 * d ^ 4 * Real.sqrt (2 * δ))
  have eq : (256 * d ^ 4 * Real.sqrt (2 * δ)) *
      (256 * d ^ 4 * Real.sqrt (2 * δ)) = 131072 * d ^ 8 * δ := by
    calc
      _ = 65536 * d ^ 8 * (Real.sqrt (2 * δ)) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * δ)]; ring
  rw [eq] at square
  linarith

#print axioms squared_magnitude_difference
#print axioms mixture_variation
#print axioms threshold

end CompatibilityDensity
