import Growth.Trials
import Growth.Whole

/-!
# From repeated blocks to the two logarithmic limits

The clock hypothesis concerns the smallest of the k+1 hitting times.
A successful trial can start at a random finite delay. Rounding down
the number of blocks and keeping half of the mean both have bounded
cost on the logarithmic scale.
-/

noncomputable section
open Filter MeasureTheory Real
open scoped NNReal Topology

namespace PA.Block

/-- An arbitrary finite delay and one lost block do not affect the rate. -/
theorem fit_blocks {m s α a : ℝ} (hm : 1 < m) (hs : 0 < s) (hα : 0 < α)
    {τ : ℕ → ℝ} (clock : Tendsto (fun n : ℕ => τ n / log n) atTop (𝓝 α⁻¹))
    (delay : ℝ) (ha : a < log m / s / α) :
    ∀ᶠ n : ℕ in atTop, ∃ r : ℕ, 1 ≤ r ∧ delay + r*s ≤ τ n ∧ (n:ℝ)^a ≤ m^r * (1/2) := by
  have ht : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have zero (C : ℝ) := (tendsto_const_nhds (x := C)).div_atTop ht
  have time := clock.sub (zero delay)
  have rate := ((time.div_const s).mul_const (log m)).sub (zero (log m + log 2))
  have gain : a < (α⁻¹-0)/s * log m - 0 := by
    convert ha using 1
    ring
  have fits := time.eventually_const_lt
    (show α⁻¹/2 < α⁻¹-0 from by linarith [inv_pos.mpr hα])
  have budget := (ht.const_mul_atTop (by positivity : 0 < α⁻¹/2)).eventually
    (eventually_ge_atTop s)
  filter_upwards [rate.eventually_const_lt gain, fits, budget, eventually_gt_atTop 1]
    with n hn hfit hbig hn'
  have hn1 : 1 < (n : ℝ) := by exact_mod_cast hn'
  have hn0 := zero_lt_one.trans hn1
  have hl := log_pos hn1
  change α⁻¹/2 < τ n / log n - delay / log n at hfit
  rw [← sub_div] at hfit
  have htime : s ≤ τ n - delay := le_trans hbig ((lt_div_iff₀ hl).mp hfit).le
  let r := ⌊(τ n - delay)/s⌋₊
  have enough : 1 ≤ (τ n - delay)/s := (one_le_div hs).mpr htime
  have can : (r:ℝ) ≤ (τ n - delay)/s :=
    Nat.floor_le (zero_le_one.trans enough)
  refine ⟨r, (Nat.le_floor (by simpa only [Nat.cast_one] using enough)), ?_, ?_⟩
  · linarith only [(le_div_iff₀ hs).mp can]
  · have m0 := zero_lt_one.trans hm
    apply (log_le_log_iff (by positivity : 0 < (n:ℝ)^a)
      (by positivity : 0 < m^r * (1/2:ℝ))).mp
    rw [log_rpow hn0, log_mul (by positivity) (by positivity), log_pow,
      log_div one_ne_zero (by norm_num), log_one]
    change a < (τ n / log n - delay / log n) / s * log m -
      (log m + log 2) / log n at hn
    have rearrange : a < ((τ n - delay) / s * log m - (log m + log 2)) / log n := by
      convert hn using 1
      ring
    have round : (τ n - delay) / s < (r:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith only [(lt_div_iff₀ hl).mp rearrange, mul_lt_mul_of_pos_right round (log_pos hm)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X τ : ℕ → Ω → ℝ} {m s α : ℝ}

theorem Trials.lower (T : Trials μ X τ s m) (hm : 1 < m) (hs : 0 < s) (hα : 0 < α)
    (clock : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => τ n ω / log n) atTop (𝓝 α⁻¹))
    {a : ℝ} (ha : a < log m / s / α) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, (n:ℝ)^a ≤ X n ω := by
  filter_upwards [T.success hm, T.fits, clock] with ω hw hfit ht
  obtain ⟨i, hi⟩ := hw
  filter_upwards [eventually_ge_atTop 2, fit_blocks hm hs hα ht (T.delay i ω) ha] with n hn h
  obtain ⟨r, hr, time, score⟩ := h
  exact (score.trans (mul_le_mul_of_nonneg_left (hi r hr)
    (pow_nonneg (zero_le_one.trans hm.le) r))).trans (hfit i r n hn time)

end PA.Block

namespace PA.Growth
open Frontier

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X τ : ℕ → Ω → ℝ} {k : ℕ} [NeZero k] {α : ℝ} {F : Mean k α}

/-- To approximate any exponent below the supremum, only one fixed block
with mean greater than one needs to be repeated. -/
structure Repetitions (μ : Measure Ω) (X τ : ℕ → Ω → ℝ) (F : Mean k α) where
  clock : ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => τ n ω / log n) atTop (𝓝 α⁻¹)
  trial : ∀ (h : ℕ) (s : ℝ≥0), 0 < h → 0 < s → 1 < F.value h (diagonal k s) →
    Block.Trials μ X τ s (F.value h (diagonal k s))

theorem Repetitions.lower (R : Repetitions μ X τ F) : LowerPowers μ X (F.gamma/α) := by
  let β := F.gamma / α
  have hα := F.population_rate_pos
  have fixed (a : ℝ) (ha : a < β) : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, (n:ℝ)^a ≤ X n ω := by
    obtain ⟨h, s, hh, hs, hm, gain⟩ := F.exists_block ((lt_div_iff₀ hα).mp ha)
    exact (R.trial h s hh hs hm).lower hm (by exact_mod_cast hs) hα R.clock
      ((lt_div_iff₀ hα).mpr gain)
  have countable : ∀ᵐ ω ∂μ, ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
      (n:ℝ)^(β - 1/((j:ℝ)+1)) ≤ X n ω :=
    ae_all_iff.mpr fun j => fixed _ (sub_lt_self _ (by positivity))
  filter_upwards [countable] with ω hw
  intro a ha
  obtain ⟨j, hj⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (show 0 < β-a from sub_pos.mpr ha))).exists
  have hj' : 1/((j:ℝ)+1) < β-a := hj
  filter_upwards [hw j, eventually_ge_atTop 1] with n hn hn1
  exact (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1 : 1 ≤ (n:ℝ))
    (by linarith only [hj'])).trans hn

end PA.Growth
