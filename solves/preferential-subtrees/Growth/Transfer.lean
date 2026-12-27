import Growth.Scale
import Mathlib.Probability.Independence.Integration

/-!
# From a deterministic time to a fixed number of vertices

On the event that every host has reached size `n`, the discrete
optimum fits in the continuous one. The event depends on holding times,
the discrete optimum on winning vertices. Independence is essential:
a positive probability of early arrival alone would not suffice.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Real

namespace PA.Growth
open Moment

/-- Compare the two scales at the deterministic time `log n / α + c`. -/
def timeScale (γ t : ℝ) : ℝ := exp (γ*t)

def clockTime (α c : ℝ) (n : ℕ) : ℝ := log n / α + c

theorem clockTime_nonneg {α c : ℝ} (hα : 0 < α) (hc : 0 ≤ c) {n : ℕ} (hn : 2 ≤ n) :
    0 ≤ clockTime α c n := by
  have hl := log_nonneg (show 1 ≤ (n : ℝ) by exact_mod_cast (show 1 ≤ n by omega))
  unfold clockTime
  positivity

theorem timeScale_clock {α c : ℝ} (γ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    timeScale γ (clockTime α c n) = exp (γ*c) * scale (γ/α) n := by
  have hn0 : 0 < (n : ℝ) := by positivity
  rw [timeScale, scale, rpow_def_of_pos hn0, ← exp_add, clockTime]
  congr 1
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- Estimate at a single size. The integrability of `Y` is only needed
at the order being transferred. -/
theorem early_arrival {X Y : Ω → ℝ} {A : Set Ω} {p : ℕ}
    (ms : MeasurableSet A) (mx : Measurable X)
    (ind : IndepFun (A.indicator (1 : Ω → ℝ)) X μ)
    (arrive : ∀ᵐ ω ∂μ, ω ∈ A → X ω ≤ Y ω)
    (hx : ∀ᵐ ω ∂μ, 0 ≤ X ω) (hy : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    (ix : Integrable (fun ω => X ω ^ p) μ) (iy : Integrable (fun ω => Y ω ^ p) μ) :
    μ.real A * moment μ X p ≤ moment μ Y p := by
  have h := ind.comp measurable_id (measurable_id.pow_const p)
  have eq := h.integral_fun_mul_eq_mul_integral
    (measurable_const.indicator ms).aestronglyMeasurable (mx.pow_const p).aestronglyMeasurable
  change (∫ ω, A.indicator (1 : Ω → ℝ) ω * X ω ^ p ∂μ) =
    (∫ ω, A.indicator (1 : Ω → ℝ) ω ∂μ) * moment μ X p at eq
  rw [integral_indicator_one ms] at eq
  have cut : (fun ω => A.indicator (1 : Ω → ℝ) ω * X ω ^ p) =
      A.indicator (fun ω => X ω ^ p) := by
    funext ω
    by_cases ha : ω ∈ A <;> simp [ha]
  rw [← eq, cut]
  apply integral_mono_ae (ix.indicator ms) iy
  filter_upwards [arrive, hx, hy] with ω hω hX hY
  by_cases ha : ω ∈ A
  · rw [Set.indicator_of_mem ha]
    exact pow_le_pow_left₀ hX (hω ha) p
  · rw [Set.indicator_of_notMem ha]
    exact pow_nonneg hY p

/-- `A n` says all hosts reached order n by `clockTime α c n`.
Only the indicator of this event needs to be independent of `X n`. -/
structure Coupling (μ : Measure Ω) (X : ℕ → Ω → ℝ) (Y : ℝ → Ω → ℝ) (α : ℝ) where
  c : ℝ
  delay : 0 ≤ c
  A : ℕ → Set Ω
  measurable : ∀ n, Measurable (X n)
  size : ∀ n, 2 ≤ n → ∀ᵐ ω ∂μ, 0 ≤ X n ω ∧ X n ω ≤ n
  nonneg : ∀ t, 0 ≤ t → ∀ᵐ ω ∂μ, 0 ≤ Y t ω
  event : ∀ n, 2 ≤ n → MeasurableSet (A n)
  likely : ∀ n, 2 ≤ n → 1/2 ≤ μ.real (A n)
  independent : ∀ n, 2 ≤ n → IndepFun ((A n).indicator (1 : Ω → ℝ)) (X n) μ
  fits : ∀ n, 2 ≤ n → ∀ᵐ ω ∂μ, ω ∈ A n → X n ω ≤ Y (clockTime α c n) ω

/-- Continuous-time analogue of `HighMoments`. -/
def TimeMoments (μ : Measure Ω) (Y : ℝ → Ω → ℝ) (γ : ℝ) : Prop :=
  ∀ m : ℕ, ∃ p : ℕ, m ≤ p ∧ ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
    Integrable (fun ω => Y t ω ^ p) μ ∧ moment μ (Y t) p ≤ C * timeScale γ t ^ p

variable {X : ℕ → Ω → ℝ} {Y : ℝ → Ω → ℝ} {α γ : ℝ}

omit [IsProbabilityMeasure μ] in
theorem Coupling.pos (L : Coupling μ X Y α) (n : ℕ) (hn : 2 ≤ n) :
    ∀ᵐ ω ∂μ, 0 ≤ X n ω := (L.size n hn).mono fun _ h => h.1

/-- Transfer every available high moment without changing the exponent. -/
theorem Coupling.highMoments (L : Coupling μ X Y α) (hα : 0 < α)
    (high : TimeMoments μ Y γ) : HighMoments μ X (γ/α) := by
  intro m
  obtain ⟨p, hp, C, hC, H⟩ := high m
  let K := exp (γ*L.c)
  have hc := L.delay
  have hk : 0 < K := by unfold K; positivity
  refine ⟨p, hp, 2*C*K^p, by positivity, ?_⟩
  intro n hn
  let t := clockTime α L.c n
  have ht : 0 ≤ t := clockTime_nonneg hα hc hn
  have ix : Integrable (fun ω => X n ω ^ p) μ := by
    apply (integrable_const ((n : ℝ)^p)).mono_nonneg
      ((L.measurable n).pow_const p).aestronglyMeasurable
    · exact (L.pos n hn).mono fun _ h => pow_nonneg h p
    · exact (L.size n hn).mono fun _ h => pow_le_pow_left₀ h.1 h.2 p
  refine ⟨ix, ?_⟩
  obtain ⟨iy, mY⟩ := H t ht
  have cost := early_arrival (L.event n hn) (L.measurable n) (L.independent n hn)
    (L.fits n hn) (L.pos n hn) (L.nonneg t ht) ix iy
  have mx : 0 ≤ moment μ (X n) p := integral_nonneg_of_ae
    ((L.pos n hn).mono fun _ h => pow_nonneg h p)
  have le := (mul_le_mul_of_nonneg_right (L.likely n hn) mx).trans (cost.trans mY)
  have e : timeScale γ t = K * scale (γ/α) n := timeScale_clock γ hn
  have endp := le
  rw [e, mul_pow] at endp
  linarith only [endp]

end PA.Growth
