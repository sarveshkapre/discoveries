import Growth.Absorption
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# The fixed-size moment scale

A cofinal set of integer moment bounds suffices. Normalize first, then
split at one. This treats nonintegral orders including those below one
without using a triangle inequality for a quasi-norm.
-/

noncomputable section
open Filter MeasureTheory Real
open scoped Topology

namespace PA.Growth
open Moment

/-- The exact power scale, including its multiplicative constant.
In particular a fixed coefficient fits into any positive power of slack. -/
def scale (β : ℝ) (n : ℕ) : ℝ := (n : ℝ)^β

theorem scale_pos (β : ℝ) {n : ℕ} (hn : 2 ≤ n) : 0 < scale β n := by
  unfold scale
  positivity

theorem scale_lt {β b : ℝ} (hb : β < b) {C : ℝ} :
    ∀ᶠ n : ℕ in atTop, C * scale β n < (n : ℝ)^b := by
  have big := (tendsto_rpow_atTop (sub_pos.mpr hb)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [big.eventually (eventually_gt_atTop C), eventually_ge_atTop 1] with n hi hn
  have hn' : 0 < (n : ℝ) := by positivity
  have h : C < (n : ℝ)^(b-β) := hi
  rw [Real.rpow_sub hn'] at h
  exact (lt_div_iff₀ (rpow_pos_of_pos hn' β)).mp h

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Real positive-order moment, without the final root. -/
def raw (μ : Measure Ω) (X : Ω → ℝ) (q : ℝ) : ℝ := ∫ ω, X ω ^ q ∂μ

/-- Integer estimates of arbitrarily high orders, at the same exponent.
The constant may depend on the chosen order but is uniform in size. -/
def HighMoments (μ : Measure Ω) (X : ℕ → Ω → ℝ) (β : ℝ) : Prop :=
  ∀ m : ℕ, ∃ p : ℕ, m ≤ p ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
    Integrable (fun ω => X n ω ^ p) μ ∧ moment μ (X n) p ≤ C * scale β n ^ p

private theorem power_split {x q : ℝ} {p : ℕ} (hx : 0 ≤ x) (hq : 0 < q)
    (hp : q ≤ p) : x ^ q ≤ 1 + x ^ p := by
  rcases le_total x 1 with h | h
  · exact le_add_of_le_of_nonneg (rpow_le_one hx h hq.le) (pow_nonneg hx _)
  · apply le_add_of_nonneg_of_le zero_le_one
    simpa only [rpow_natCast] using rpow_le_rpow_of_exponent_le h hp

variable [IsProbabilityMeasure μ]

/-- Split a normalized moment at one, proving integrability at the
smaller order as part of the estimate. -/
theorem smaller_order {Y : Ω → ℝ} {p : ℕ} {q : ℝ} (hq : 0 < q) (hp : q ≤ p)
    (meas : Measurable Y) (pos : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    (hi : Integrable (fun ω => Y ω ^ p) μ) :
    Integrable (fun ω => Y ω ^ q) μ ∧ raw μ Y q ≤ 1 + moment μ Y p := by
  have upper : Integrable (fun ω => 1 + Y ω ^ p) μ := (integrable_const 1).add hi
  have rel : ∀ᵐ ω ∂μ, Y ω ^ q ≤ 1 + Y ω ^ p :=
    pos.mono fun _ hx => power_split hx hq hp
  have low := upper.mono_nonneg (meas.pow_const q).aestronglyMeasurable
    (pos.mono fun _ hx => rpow_nonneg hx q) rel
  refine ⟨low, ?_⟩
  have h := integral_mono_ae low upper rel
  rw [integral_add (integrable_const 1) hi, integral_const, probReal_univ, one_smul] at h
  exact h

variable {X : ℕ → Ω → ℝ} {β : ℝ}

/-- Uniform moment-mean bound for every real order `q > 0`. -/
theorem HighMoments.all_orders (high : HighMoments μ X β)
    (meas : ∀ n, Measurable (X n)) (pos : ∀ n, 2 ≤ n → ∀ᵐ ω ∂μ, 0 ≤ X n ω)
    {q : ℝ} (hq : 0 < q) :
    ∃ K : ℝ, 0 < K ∧ ∀ n, 2 ≤ n → Integrable (fun ω => X n ω ^ q) μ ∧
      raw μ (X n) q ^ q⁻¹ ≤ K * scale β n := by
  obtain ⟨m, hm⟩ := exists_nat_gt q
  obtain ⟨p, hp, C, hC, H⟩ := high m
  refine ⟨(1+C)^q⁻¹, by positivity, ?_⟩
  intro n hn
  obtain ⟨hInt, hM⟩ := H n hn
  let s := scale β n
  have hs : 0 < s := scale_pos β hn
  let Y := fun ω => X n ω / s
  have ip : Integrable (fun ω => Y ω ^ p) μ := by
    simp only [Y, div_pow]
    exact hInt.div_const _
  have bound : moment μ Y p ≤ C := by
    rw [moment]
    simp only [Y, div_pow, integral_div]
    exact (div_le_iff₀ (by positivity)).mpr hM
  have qp := hm.le.trans (Nat.cast_le.mpr hp : (m:ℝ) ≤ p)
  obtain ⟨iq, eq⟩ := smaller_order hq qp ((meas n).div_const s)
    ((pos n hn).mono fun _ hx => div_nonneg hx hs.le) ip
  have recover : (fun ω => X n ω ^ q) =ᵐ[μ] fun ω => Y ω ^ q * s ^ q := by
    filter_upwards [pos n hn] with ω hx
    dsimp [Y]
    rw [div_rpow hx hs.le, div_mul_cancel₀ _ (rpow_pos_of_pos hs q).ne']
  refine ⟨(iq.mul_const _).congr recover.symm, ?_⟩
  have low : 0 ≤ raw μ Y q := integral_nonneg_of_ae
    ((pos n hn).mono fun _ hx => rpow_nonneg (div_nonneg hx hs.le) q)
  have eval : raw μ (X n) q = raw μ Y q * s ^ q := by
    rw [raw, integral_congr_ae recover, integral_mul_const, raw]
  rw [eval, Real.mul_rpow low (by positivity), Real.rpow_rpow_inv hs.le hq.ne']
  exact mul_le_mul_of_nonneg_right
    (rpow_le_rpow low (eq.trans (by linarith only [bound])) (by positivity)) hs.le

end PA.Growth
