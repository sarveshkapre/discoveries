import Growth.Survival

/-!
# Many starts for one block

The variation of the normalized count at stage n is at most
`v / m^(n+2)` when m and v are the offspring mean and variance.
The stages within a trial may be highly dependent. Only the success
events of separate trials need independence.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal Topology

namespace PA.Block
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m s : ℝ} {X τ : ℕ → Ω → ℝ}

/-- Normalized counts for repeated matches with block length s and
offspring mean m. The event `delay + r*s ≤ τ n` means r repetitions
fit in every host by the time all are observed at order n. -/
structure Trials (μ : Measure Ω) (X τ : ℕ → Ω → ℝ) (s m : ℝ) where
  v : ℝ
  variance : 0 ≤ v
  M : ℕ → ℕ → Ω → ℝ
  history : ℕ → Filtration ℕ mΩ
  mart : ∀ i, Martingale (M i) (history i) μ
  first : ∀ i, (∫ ω, M i 0 ω ∂μ) = 1
  initial : ∀ i, (∫ ω, M i 0 ω ^ 2 ∂μ) = 1
  finite : ∀ i r, Integrable (fun ω => M i r ω ^ 2) μ
  step : ∀ i r, (∫ ω, M i (r+1) ω ^ 2 ∂μ) ≤ (∫ ω, M i r ω ^ 2 ∂μ) + v / m^(r+2)
  independent : iIndepSet (fun i => wins (M i)) μ
  delay : ℕ → Ω → ℝ
  fits : ∀ᵐ ω ∂μ, ∀ (i r n : ℕ), 2 ≤ n → delay i ω + r*s ≤ τ n ω →
    m^r * M i r ω ≤ X n ω

omit [IsProbabilityMeasure μ] in
theorem Trials.second (T : Trials μ X τ s m) (hm : 1 < m) (i n : ℕ) :
    (∫ ω, T.M i n ω ^ 2 ∂μ) ≤ 1 + T.v / m^2 * (1-m⁻¹)⁻¹ := by
  have hm0 := zero_lt_one.trans hm
  have hv := T.variance
  have h : (∫ ω, T.M i n ω ^ 2 ∂μ) ≤
      1 + T.v / m^2 * ∑ j ∈ Finset.range n, m⁻¹ ^ j := by
    induction n with
    | zero => simp [T.initial]
    | succ n ih =>
      apply (T.step i n).trans
      rw [Finset.sum_range_succ, mul_add, ← add_assoc]
      refine add_le_add ih (le_of_eq ?_)
      rw [pow_add, inv_pow]
      field_simp
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (Growth.geom_le (by positivity) (inv_lt_one_of_one_lt₀ hm) n) (by positivity)) _)

/-- Almost surely one trial stays above half of m^r at every stage r≥1. -/
theorem Trials.success (T : Trials μ X τ s m) (hm : 1 < m) :
    ∀ᵐ ω ∂μ, ∃ i, ∀ r : ℕ, 1 ≤ r → 1/2 ≤ T.M i r ω := by
  let C := 1 + T.v / m^2 * (1-m⁻¹)⁻¹
  have h : 0 < 1 - m⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hm)
  have hv := T.variance
  have hc : 0 < C := by unfold C; positivity
  have good := some_trial (fun i => wins_measurable (T.mart i)) T.independent
    (ENNReal.ofReal_pos.mpr (show 0 < 1/(4*C) by positivity)) fun i =>
      wins_mass hc (T.mart i) (T.first i) (T.finite i) (T.second hm i)
  filter_upwards [good] with ω hw
  obtain ⟨i, hi⟩ := hw
  exact ⟨i, fun r hr => wins.step hi r hr⟩

end PA.Block
