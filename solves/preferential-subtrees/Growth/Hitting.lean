import Growth.ClockMean
import Growth.Series
import Growth.Waiting

/-!
# A clock bound valid at every size

Independent exponential waiting times have centered sums converging
almost surely. Together with the harmonic comparison this gives one
random additive error bound valid at every size.
-/

open Filter MeasureTheory ProbabilityTheory Real Finset
open scoped Topology ENNReal
noncomputable section
namespace PA.Clock

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : BirthRate}

/-- The initial edge has two vertices. Only sizes n≥2 are used. -/
def hit (Z : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ := ∑ i ∈ range (n-2), Z i ω

/-- At size i+2 the total rate is 2a+αi. -/
structure Holding (μ : Measure Ω) (f : BirthRate) (Z : ℕ → Ω → ℝ) : Prop where
  measurable : ∀ i, Measurable (Z i)
  independent : iIndepFun Z μ
  law : ∀ i, HasLaw (Z i) (expMeasure (f.edgeRate i)) μ

variable [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ}

/-- The centered arrival time has a finite almost sure limit. -/
theorem Holding.centered_limit (H : Holding μ f Z) :
    ∀ᵐ ω ∂μ, ∃ c : ℝ, Tendsto
      (fun n => hit Z (n+3) ω - f.meanTime (n+1)) atTop (𝓝 c) := by
  let U (i : ℕ) (ω : Ω) := Z i ω - (f.edgeRate i)⁻¹
  have meas (i : ℕ) : StronglyMeasurable (U i) :=
    ((H.measurable i).sub measurable_const).stronglyMeasurable
  have ind : iIndepFun U μ := H.independent.comp (fun i x => x - (f.edgeRate i)⁻¹)
    (fun _ => measurable_id.sub measurable_const)
  have lp (i : ℕ) := exp_memLp (H.law i) (f.edgeRate_pos i)
  have fine (i : ℕ) : MemLp (U i) 2 μ := (lp i).sub (memLp_const _)
  have mean (i : ℕ) : (∫ ω, U i ω ∂μ) = 0 := by
    unfold U
    rw [integral_sub ((lp i).integrable (by norm_num)) (integrable_const _),
      exp_mean (H.law i) (f.edgeRate_pos i), integral_const, probReal_univ, one_smul, sub_self]
  obtain ⟨C, hc, h⟩ := f.finite_variance
  have var (n : ℕ) : ∑ i ∈ range n, variance (U i) μ ≤ C := by
    refine le_trans (sum_le_sum ?_) (h n)
    intro i _
    unfold U
    rw [variance_sub_const (lp i).aestronglyMeasurable, exp_variance (H.law i) (f.edgeRate_pos i)]
  have hh := series_converges meas ind fine mean hc var
  simpa only [U, sum_sub_distrib, hit, Nat.add_sub_cancel, BirthRate.meanTime,
    show ∀ n : ℕ, n+3-2 = n+1 from by intro; omega] using hh

/-- For almost every sample a single natural number controls all sizes. -/
theorem Holding.bounded (H : Holding μ f Z) :
    ∀ᵐ ω ∂μ, ∃ b : ℕ, ∀ n : ℕ, 2 ≤ n →
      |hit Z n ω - log n / f.alpha| ≤ b := by
  filter_upwards [H.centered_limit] with ω hw
  obtain ⟨c, hc⟩ := hw
  obtain ⟨B, hB⟩ := hc.abs.bddAbove_range
  obtain ⟨b, hb⟩ := exists_nat_gt (max (B + f.bias) |hit Z 2 ω - log (2:ℕ) / f.alpha|)
  refine ⟨b, ?_⟩
  intro n hn
  rcases eq_or_lt_of_le hn with rfl | hn'
  · exact (le_max_right _ _).trans hb.le
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 3 ≤ n by omega)
  have h₁ : |hit Z (j+3) ω - f.meanTime (j+1)| ≤ B := hB ⟨j, rfl⟩
  exact (abs_sub_le _ (f.meanTime (j+1)) _).trans
    ((add_le_add h₁ (f.time_close j)).trans ((le_max_left _ _).trans hb.le))

end PA.Clock
