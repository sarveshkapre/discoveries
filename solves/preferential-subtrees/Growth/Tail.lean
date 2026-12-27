import Growth.Scale
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# A common upper exponent for every positive order

For every `b > β` and `D > 0`, a sufficiently high moment makes
`Pr[X n ≥ n^b] ≤ n^(-D)` eventually. A single probability-one event
then works simultaneously for all real `b > β`.
-/

noncomputable section
open Filter MeasureTheory Real
open scoped Topology ENNReal

namespace PA.Growth
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A level set pays for its mass in any positive moment. -/
theorem level_cost {Y : Ω → ℝ} {u q : ℝ} (hu : 0 ≤ u) (hq : 0 < q)
    (pos : ∀ᵐ ω ∂μ, 0 ≤ Y ω) (hi : Integrable (fun ω => Y ω ^ q) μ) :
    u ^ q * μ.real {ω | u ≤ Y ω} ≤ raw μ Y q := by
  have le : {ω | u ≤ Y ω} ⊆ {ω | u ^ q ≤ Y ω ^ q} :=
    fun _ h => rpow_le_rpow hu h hq.le
  exact (mul_le_mul_of_nonneg_left (measureReal_mono le) (rpow_nonneg hu q)).trans
    (mul_meas_ge_le_integral_of_nonneg (pos.mono fun _ hx => rpow_nonneg hx q) hi _)

variable {X : ℕ → Ω → ℝ} {β : ℝ}
    (high : HighMoments μ X β) (meas : ∀ n, Measurable (X n))
    (pos : ∀ n, 2 ≤ n → ∀ᵐ ω ∂μ, 0 ≤ X n ω)

include high meas pos

theorem HighMoments.eventually_raw_lt {q b : ℝ} (hq : 0 < q) (hb : β < b) :
    ∀ᶠ n : ℕ in atTop, Integrable (fun ω => X n ω ^ q) μ ∧
      raw μ (X n) q < (n : ℝ)^(b*q) := by
  obtain ⟨K, _, hK⟩ := high.all_orders meas pos hq
  filter_upwards [eventually_ge_atTop 2, scale_lt (C := K) hb] with n hn hs
  have hp : 0 ≤ raw μ (X n) q := integral_nonneg_of_ae
    ((pos n hn).mono fun _ hx => rpow_nonneg hx q)
  refine ⟨(hK n hn).1, ?_⟩
  rw [rpow_mul (Nat.cast_nonneg n)]
  simpa only [rpow_inv_rpow hp hq.ne'] using rpow_lt_rpow
    (rpow_nonneg hp _) ((hK n hn).2.trans_lt hs) hq

/-- With any fixed power of slack the upper tail beats every polynomial. -/
theorem HighMoments.tail {b D : ℝ} (hb : β < b) (hD : 0 < D) :
    ∀ᶠ n : ℕ in atTop, μ.real {ω | (n : ℝ)^b ≤ X n ω} ≤ (n : ℝ)^(-D) := by
  let q := 2*D/(b-β)
  have hq : 0 < q := div_pos (by positivity) (sub_pos.mpr hb)
  have ident : (β + (b-β)/2)*q = b*q + -D := by
    have eq : q * (b-β) = 2*D := div_mul_cancel₀ _ (sub_pos.mpr hb).ne'
    linarith only [eq]
  filter_upwards [eventually_ge_atTop 2, high.eventually_raw_lt meas pos hq
    (show β < β + (b-β)/2 by linarith)] with n hn h
  have hn' : 0 < (n : ℝ) := by positivity
  have cost := level_cost (rpow_nonneg hn'.le b) hq (pos n hn) h.1
  have h' := cost.trans h.2.le
  rw [ident, rpow_add hn', rpow_mul hn'.le] at h'
  exact le_of_mul_le_mul_left h' (by positivity)

/-- Summability only needs the special case `D = 2`. -/
theorem HighMoments.ae_upper_fixed {b : ℝ} (hb : β < b) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, X n ω < (n : ℝ)^b := by
  let s (n : ℕ) := {ω | (n : ℝ)^b ≤ X n ω}
  have H : Summable (fun n => μ.real (s n)) := by
    apply Summable.of_norm_bounded_eventually_nat
      (Real.summable_nat_rpow.mpr (show -(2:ℝ) < -1 by norm_num))
    filter_upwards [high.tail meas pos hb (show (0:ℝ) < 2 by norm_num)] with n hn
    simpa only [Real.norm_of_nonneg measureReal_nonneg] using hn
  have eq (n : ℕ) : ENNReal.ofReal (μ.real (s n)) = μ (s n) := ofReal_measureReal
  have fin : ∑' n, μ (s n) ≠ ∞ := by
    simpa only [eq] using H.tsum_ofReal_lt_top.ne
  filter_upwards [ae_eventually_notMem fin] with ω h
  exact h.mono fun _ hn => lt_of_not_ge hn

/-- Countably many slacks suffice. No coupling assumption between sizes. -/
theorem HighMoments.ae_upper :
    ∀ᵐ ω ∂μ, ∀ b > β, ∀ᶠ n : ℕ in atTop, X n ω < (n : ℝ)^b := by
  have all : ∀ᵐ ω ∂μ, ∀ j : ℕ, ∀ᶠ n : ℕ in atTop,
      X n ω < (n : ℝ)^(β + 1/((j:ℝ)+1)) :=
    ae_all_iff.mpr fun _ => high.ae_upper_fixed meas pos (lt_add_of_pos_right _ (by positivity))
  filter_upwards [all] with ω h
  intro b hb
  obtain ⟨j, hj⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
    (gt_mem_nhds (sub_pos.mpr hb))).exists
  have hj' : 1/((j:ℝ)+1) < b - β := hj
  filter_upwards [h j, eventually_ge_atTop 1] with n hn hn'
  exact hn.trans_le (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn') (by linarith))

end PA.Growth
