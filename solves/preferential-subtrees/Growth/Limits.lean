import Growth.Tail
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# What the two growth estimates imply

High moments pay for the upper bound. For the lower bound it is enough
to beat every smaller power almost surely. We use the same elementary
squeeze twice, first for individual outcomes and then for the moments.
-/

noncomputable section
open Filter MeasureTheory Real
open scoped Topology

namespace PA.Growth

/-- A power sandwich, allowing a fixed factor in the exponent.
For a sample path take `q = 1`, for its qth moment take `q > 0`. -/
theorem log_limit {Y : ℕ → ℝ} {β q : ℝ} (hq : 0 < q)
    (lo : ∀ a < β, ∀ᶠ n : ℕ in atTop, (n : ℝ)^(a*q) ≤ Y n)
    (hi : ∀ b > β, ∀ᶠ n : ℕ in atTop, Y n < (n : ℝ)^(b*q)) :
    Tendsto (fun n : ℕ => log (Y n) / (q * log n)) atTop (𝓝 β) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨a', haa, ha'⟩ := exists_between ha
    filter_upwards [lo a' ha', eventually_gt_atTop 1] with n hn hn'
    have h : 1 < (n : ℝ) := by exact_mod_cast hn'
    have hp : 0 < (n : ℝ) := zero_lt_one.trans h
    have hl := log_pos h
    apply (lt_div_iff₀ (mul_pos hq hl)).mpr
    have cmp := rpow_lt_rpow_of_exponent_lt h (mul_lt_mul_of_pos_right haa hq)
    have hlog := log_lt_log (by positivity) (cmp.trans_le hn)
    rwa [log_rpow hp, mul_assoc] at hlog
  · intro b hb
    filter_upwards [hi b hb, lo (β-1) (by linarith), eventually_gt_atTop 1] with n hn hp hn'
    have h : 1 < (n : ℝ) := by exact_mod_cast hn'
    have hn0 := zero_lt_one.trans h
    apply (div_lt_iff₀ (mul_pos hq (log_pos h))).mpr
    have hlog := log_lt_log ((rpow_pos_of_pos hn0 _).trans_le hp) hn
    rwa [log_rpow hn0, mul_assoc] at hlog

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : ℕ → Ω → ℝ} {β : ℝ}

/-- A lower bound on one common probability space for the growing trees. -/
def LowerPowers (μ : Measure Ω) (X : ℕ → Ω → ℝ) (β : ℝ) : Prop :=
  ∀ᵐ ω ∂μ, ∀ a < β, ∀ᶠ n : ℕ in atTop, (n : ℝ)^a ≤ X n ω

/-- An eventual almost sure lower estimate implies the corresponding
level sets have probability tending to one. -/
theorem LowerPowers.probability (low : LowerPowers μ X β)
    (meas : ∀ n, Measurable (X n)) {a : ℝ} (ha : a < β) :
    Tendsto (fun n : ℕ => μ.real {ω | (n : ℝ)^a ≤ X n ω}) atTop (𝓝 1) := by
  let s (n : ℕ) := {ω | (n : ℝ)^a ≤ X n ω}
  let I (n : ℕ) := (s n).indicator (1 : Ω → ℝ)
  have ms (n : ℕ) : MeasurableSet (s n) := measurableSet_le measurable_const (meas n)
  have mi (n : ℕ) : AEStronglyMeasurable (I n) μ :=
    (measurable_const.indicator (ms n)).aestronglyMeasurable
  have bound (n : ℕ) : ∀ᵐ ω ∂μ, ‖I n ω‖ ≤ (1:ℝ) := by
    filter_upwards with ω
    by_cases h : ω ∈ s n <;> simp [I, h]
  have lim : ∀ᵐ ω ∂μ, Tendsto (fun n => I n ω) atTop (𝓝 1) := by
    filter_upwards [low] with ω h
    apply tendsto_const_nhds.congr'
    filter_upwards [h a ha] with n hn
    exact (Set.indicator_of_mem (show ω ∈ s n from hn) (1 : Ω → ℝ)).symm
  have h := tendsto_integral_of_dominated_convergence (F := I) (f := fun _ => (1:ℝ))
    (fun _ => 1) mi (integrable_const 1) bound lim
  have eval (n : ℕ) : (∫ ω, I n ω ∂μ) = μ.real (s n) := integral_indicator_one (ms n)
  simpa only [eval, integral_const, probReal_univ, one_smul] using h

/-- A fixed positive mass is already sufficient for the lower moment exponent. -/
theorem LowerPowers.eventually_raw_ge (low : LowerPowers μ X β)
    (meas : ∀ n, Measurable (X n)) (pos : ∀ n, 2 ≤ n → ∀ᵐ ω ∂μ, 0 ≤ X n ω)
    {a q : ℝ} (ha : a < β) (hq : 0 < q)
    (int : ∀ n, 2 ≤ n → Integrable (fun ω => X n ω ^ q) μ) :
    ∀ᶠ n : ℕ in atTop, (n : ℝ)^(a*q) ≤ raw μ (X n) q := by
  obtain ⟨b, ab, hb⟩ := exists_between ha
  have asymp := (tendsto_rpow_atTop (mul_pos (sub_pos.mpr ab) hq)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 2, (low.probability meas hb).eventually
    (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)), asymp.eventually (eventually_ge_atTop 2)]
    with n hn hμ hc
  have hn0 : 0 < (n : ℝ) := by positivity
  have big : 2 ≤ (n : ℝ)^((b-a)*q) := hc
  have mass : 1/2 < μ.real {ω | (n : ℝ)^b ≤ X n ω} := hμ
  apply le_trans _ (level_cost (rpow_nonneg hn0.le b) hq (pos n hn) (int n hn))
  rw [← rpow_mul hn0.le, show b*q = a*q + (b-a)*q by ring, rpow_add hn0, mul_assoc]
  refine le_mul_of_one_le_right (by positivity) ?_
  exact le_trans (by norm_num : (1:ℝ) ≤ 2*(1/2)) (mul_le_mul big mass.le (by norm_num)
    (by positivity))

variable (high : HighMoments μ X β) (meas : ∀ n, Measurable (X n))
  (pos : ∀ n, 2 ≤ n → ∀ᵐ ω ∂μ, 0 ≤ X n ω) (low : LowerPowers μ X β)

include high meas pos low

theorem HighMoments.ae_log_limit :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => log (X n ω) / log n) atTop (𝓝 β) := by
  filter_upwards [low, high.ae_upper meas pos] with ω lo hi
  simpa only [one_mul] using log_limit (Y := fun n => X n ω) (β := β) zero_lt_one
    (by simpa only [mul_one] using lo) (by simpa only [mul_one] using hi)

theorem HighMoments.log_moment_limit {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n : ℕ => log (raw μ (X n) q) / (q * log n)) atTop (𝓝 β) := by
  obtain ⟨_, _, H⟩ := high.all_orders meas pos hq
  exact log_limit hq
    (fun _ ha => low.eventually_raw_ge meas pos ha hq fun n hn => (H n hn).1)
    (fun _ hb => (high.eventually_raw_lt meas pos hq hb).mono fun _ h => h.2)

end PA.Growth
