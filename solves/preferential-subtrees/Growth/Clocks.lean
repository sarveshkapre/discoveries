import Growth.Hitting
import Growth.Transfer

/-!
# A single clock event for all finite sizes

The clock array records one row of holding times per host. The rows
need not be mutually independent for the timing estimates. For the
transfer of moments we use independence of the array from each
fixed-size optimum, a separate hypothesis.
-/

noncomputable section
open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology

namespace PA.Clock

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} [NeZero k] {f : BirthRate}

/-- Holding times of all hosts, indexed first by host then birth. -/
abbrev Array (k : ℕ) := Fin k → ℕ → ℝ

/-- A common event involving clocks alone. -/
def close (f : BirthRate) (k b : ℕ) : Set (Array k) :=
  {z | ∀ i n, 2 ≤ n → |(∑ j ∈ Finset.range (n-2), z i j) - log n / f.alpha| ≤ b}

omit [NeZero k] in
theorem close_measurable (f : BirthRate) (k b : ℕ) : MeasurableSet (close f k b) := by
  simp only [close, Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun n =>
    MeasurableSet.iInter fun _ => ?_
  apply measurableSet_le _ measurable_const
  fun_prop

/-- The first time any host reaches size n. -/
def earliest (Z : Ω → Array k) (n : ℕ) (ω : Ω) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => ∑ j ∈ Finset.range (n-2), Z ω i j)

/-- Every row has the prescribed exponential holding times. -/
def Rows (μ : Measure Ω) (f : BirthRate) (Z : Ω → Array k) : Prop :=
  ∀ i, Holding μ f (fun j ω => Z ω i j)

variable {Z : Ω → Array k} [IsProbabilityMeasure μ]

omit [NeZero k] [IsProbabilityMeasure μ] in
theorem Rows.measurable (R : Rows μ f Z) : Measurable Z :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => (R i).measurable j

omit [NeZero k] in
theorem Rows.bounded (R : Rows μ f Z) : ∀ᵐ ω ∂μ, ∃ b, Z ω ∈ close f k b := by
  have per : ∀ᵐ ω ∂μ, ∀ i, ∃ b : ℕ, ∀ n : ℕ, 2 ≤ n →
      |(∑ j ∈ Finset.range (n-2), Z ω i j) - log n / f.alpha| ≤ b :=
    ae_all_iff.mpr fun i => (R i).bounded
  filter_upwards [per] with ω hw
  choose b hb using hw
  obtain ⟨B, hB⟩ := Finite.bddAbove_range b
  exact ⟨B, fun i n hn => (hb i n hn).trans (Nat.cast_le.mpr (hB ⟨i, rfl⟩))⟩

/-- The time usable for the lower construction has the desired rate. -/
theorem Rows.limit (R : Rows μ f Z) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => earliest Z n ω / log n) atTop (𝓝 f.alpha⁻¹) := by
  filter_upwards [R.bounded] with ω hw
  obtain ⟨b, hb⟩ := hw
  have big : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have small := (tendsto_const_nhds (x := (b:ℝ))).div_atTop big
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ small
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hl : 0 < log n := log_pos (by exact_mod_cast (show 1 < n by omega))
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => ∑ j ∈ Finset.range (n-2), Z ω i j)
  rw [Real.dist_eq, show earliest Z n ω / log n - f.alpha⁻¹ =
    (earliest Z n ω - log n / f.alpha) / log n from by
      rw [sub_div, div_eq_mul_inv (log n) f.alpha, mul_div_cancel_left₀ _ hl.ne'],
    abs_div, abs_of_pos hl, earliest, hi]
  exact div_le_div_of_nonneg_right (hb i n hn) hl.le

omit [NeZero k] in
/-- A deterministic additive allowance can be chosen without a tail estimate. -/
theorem Rows.allowance (R : Rows μ f Z) : ∃ b : ℕ, 1/2 ≤ μ.real (Z ⁻¹' close f k b) := by
  let A (b : ℕ) := Z ⁻¹' close f k b
  have inc : Monotone A := fun _ _ h _ hw i n hn =>
    (hw i n hn).trans (Nat.cast_le.mpr h)
  have meas : MeasurableSet (⋃ b, A b) :=
    MeasurableSet.iUnion fun b => (close_measurable f k b).preimage R.measurable
  have full : μ (⋃ b, A b) = 1 := by
    apply (prob_compl_eq_zero_iff meas).mp
    apply ae_iff.mp
    filter_upwards [R.bounded] with ω h using Set.mem_iUnion.mpr h
  have lim := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp
    (tendsto_measure_iUnion_atTop inc (μ := μ))
  rw [full, ENNReal.toReal_one] at lim
  obtain ⟨b, hb⟩ := (lim.eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num)).exists
  exact ⟨b, hb.le⟩

end PA.Clock
