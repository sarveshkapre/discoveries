import Growth.Absorption
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Bounds with a random cutoff

The height of a finite sample is allowed to vary. The estimate for
each deterministic cutoff must have the same constant. Taking a
minimum lets the target itself serve as a dominating function.
-/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace PA.Moment

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Pass bounds through an almost surely finite truncation. No
measurability or independence of the cutoff is needed. -/
theorem integral_le_of_covered {X : Ω → ℝ} {Y : ℕ → Ω → ℝ} {K : ℝ}
    (ix : Integrable X μ) (iy : ∀ n, Integrable (Y n) μ)
    (hx : ∀ᵐ ω ∂μ, 0 ≤ X ω) (hy : ∀ n, ∀ᵐ ω ∂μ, 0 ≤ Y n ω)
    (cover : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, X ω ≤ Y n ω)
    (est : ∀ n, (∫ ω, Y n ω ∂μ) ≤ K) : (∫ ω, X ω ∂μ) ≤ K := by
  let Z (n : ℕ) := X ⊓ Y n
  have iz (n : ℕ) : Integrable (Z n) μ := ix.inf (iy n)
  have bound (n : ℕ) : ∀ᵐ ω ∂μ, ‖Z n ω‖ ≤ X ω := by
    filter_upwards [hx, hy n] with ω hu hv
    have h : 0 ≤ Z n ω := le_min hu hv
    rw [Real.norm_of_nonneg h]
    exact min_le_left _ _
  have lim : ∀ᵐ ω ∂μ, Tendsto (fun n => Z n ω) atTop (𝓝 (X ω)) := by
    filter_upwards [cover] with ω h
    exact tendsto_const_nhds.congr' (h.mono fun n hn => (min_eq_left hn).symm)
  apply le_of_tendsto (tendsto_integral_of_dominated_convergence X
    (fun n => (iz n).aestronglyMeasurable) ix bound lim)
  exact Eventually.of_forall fun n =>
    (integral_mono (iz n) (iy n) inf_le_right).trans (est n)

end PA.Moment
