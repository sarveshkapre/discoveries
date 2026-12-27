import Growth.GammaTail
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Order.Interval.Set.Pi

/-!
# Thinning a shared random intensity

If `G` has independent gamma entries and `ψ` is increasing in each
coordinate, the second moment of `ψ(G/3)` is controlled by the square of
the **first** moment of `ψ(G)`. This does not declare the two restricted
trees independent. They share the original mixing variables.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace PA.Thinning

/-- Independent mixing intensities, one per host. -/
def law (a : ℝ) (k : ℕ) : Measure (Fin k → ℝ) :=
  Measure.pi (fun _ => gammaMeasure a 1)

/-- Each root child is retained with probability one third. -/
def third {k : ℕ} (x : Fin k → ℝ) : Fin k → ℝ := fun i => x i / 3

variable {k : ℕ} {a : ℝ}

/-- First take an upper orthant, then use the exact product law. -/
theorem orthant (ha : 0 < a) (g : Fin k → ℝ) :
    1 ≤ (∏ i, price a (g i)) * (law a k).real (Ici (third g)) := by
  have : IsProbabilityMeasure (gammaMeasure a 1) := isProbabilityMeasure_gammaMeasure ha one_pos
  rw [law, measureReal_def, ← pi_univ_Ici, Measure.pi_pi, ENNReal.toReal_prod,
    ← Finset.prod_mul_distrib]
  exact Finset.one_le_prod (fun i _ => one_le_price_tail ha (g i))

theorem pointwise (ha : 0 < a) {ψ : (Fin k → ℝ) → ℝ}
    (nonneg : ∀ g, 0 ≤ ψ g) (mono : Monotone ψ) (hi : Integrable ψ (law a k))
    (g : Fin k → ℝ) :
    ψ (third g) ≤ (∏ i, price a (g i)) * ∫ x, ψ x ∂law a k := by
  have : IsProbabilityMeasure (gammaMeasure a 1) := isProbabilityMeasure_gammaMeasure ha one_pos
  have prob : IsProbabilityMeasure (law a k) := by unfold law; infer_instance
  have lower : (law a k).real (Ici (third g)) * ψ (third g) ≤ ∫ x, ψ x ∂law a k := by
    have left := setIntegral_ge_of_const_le (μ := law a k) (f := ψ)
      (c := ψ (third g)) (s := Ici (third g)) measurableSet_Ici (measure_ne_top _ _)
      (fun x hx => mono hx) hi.integrableOn
    exact left.trans (setIntegral_le_integral hi (ae_of_all _ nonneg))
  calc
    _ ≤ ((∏ i, price a (g i)) * (law a k).real (Ici (third g))) * ψ (third g) :=
      le_mul_of_one_le_left (nonneg _) (orthant ha g)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left lower
        (Finset.prod_nonneg fun i _ => (price_pos ha (g i)).le)

/-- The one-third thinning estimate with an explicit constant.
The shape is `1+a` in the notation of the affine attachment model. -/
theorem square_integral (ha : 0 < a) {ψ : (Fin k → ℝ) → ℝ}
    (nonneg : ∀ g, 0 ≤ ψ g) (mono : Monotone ψ) (hm : Measurable ψ)
    (hi : Integrable ψ (law a k)) :
    Integrable (fun g => ψ (third g) ^ 2) (law a k) ∧
    (∫ g, ψ (third g) ^ 2 ∂law a k) ≤ second a ^ k * (∫ g, ψ g ∂law a k) ^ 2 := by
  have : IsProbabilityMeasure (gammaMeasure a 1) := isProbabilityMeasure_gammaMeasure ha one_pos
  let m := ∫ g, ψ g ∂law a k
  let f := fun (_ : Fin k) (x : ℝ) => price a x ^ 2
  have prodInt : Integrable (fun g : Fin k → ℝ => ∏ i, f i (g i)) (law a k) :=
    Integrable.fintype_prod (μ := fun _ => gammaMeasure a 1) (f := f)
      (fun _ => integrable_price_sq ha)
  have prodEq : (∫ g, ∏ i, f i (g i) ∂law a k) = second a ^ k := by
    rw [law, integral_fintype_prod_eq_prod f]
    simp only [f, integral_price_sq ha, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have bound : ∀ g : Fin k → ℝ, ψ (third g) ^ 2 ≤ (∏ i, f i (g i)) * m^2 := by
    intro g
    have h := pow_le_pow_left₀ (nonneg _) (pointwise ha nonneg mono hi g) 2
    rwa [mul_pow, ← Finset.prod_pow] at h
  have measurable : Measurable (fun g : Fin k → ℝ => ψ (third g) ^ 2) := by
    have third_meas : Measurable (third (k := k)) :=
      measurable_pi_lambda _ fun i => (measurable_pi_apply i).div_const _
    exact (hm.comp third_meas).pow_const _
  have hψ := (prodInt.mul_const (m^2)).mono_nonneg measurable.aestronglyMeasurable
    (ae_of_all _ fun g => sq_nonneg _) (ae_of_all _ bound)
  refine ⟨hψ, ?_⟩
  have h := integral_mono hψ (prodInt.mul_const (m^2)) bound
  rwa [integral_mul_const, prodEq] at h

end PA.Thinning
