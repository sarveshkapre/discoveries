import Growth.Truncate
import Growth.Transfer
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Removing the cost of cutting the connecting paths

At any depth in the first host at most a constant number of bushes
can hang from the connecting paths. Their largest possible size has
a geometrically decaying high moment. Charge a factor 2 per level
*after* taking the power. The inverse weights are summable, however
large the finite tree turns out to be.
-/

noncomputable section
open Finset Filter MeasureTheory Real

namespace PA.Growth
open Moment

/-- Cost of summing one geometrically weighted maximum over all depths. -/
def layers (p : ℕ) : ℝ := (1 - ((2 : ℝ)^((p:ℝ)⁻¹))⁻¹)⁻¹

theorem layers_pos {p : ℕ} (hp : 0 < p) : 0 < layers p :=
  inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ (one_lt_rpow (by norm_num) (by positivity))))

theorem geom_le {a : ℝ} (ha : 0 ≤ a) (h : a < 1) (n : ℕ) :
    ∑ i ∈ range n, a^i ≤ (1-a)⁻¹ := by
  rw [← tsum_geometric_of_lt_one ha h]
  exact (summable_geometric_of_lt_one ha h).sum_le_tsum _ fun i _ => pow_nonneg ha i

/-- Deterministic weighted bound. A score at level d can cost
at most `2^(-d/p)` times the common budget. -/
theorem weighted_layers {p : ℕ} (hp : 0 < p) (v : ℕ → ℝ)
    (hv : ∀ d, 0 ≤ v d) (n : ℕ) :
    (∑ d ∈ range n, v d)^p ≤ layers p ^ p * ∑ d ∈ range n, 2^d * v d ^ p := by
  let A := ∑ d ∈ range n, 2^d * v d ^ p
  let u := (2:ℝ)^((p:ℝ)⁻¹)
  have hu : 1 < u := one_lt_rpow (by norm_num) (by positivity)
  have up : u ^ p = 2 := rpow_inv_natCast_pow (by norm_num) hp.ne'
  have hu0 : 0 < u := zero_lt_one.trans hu
  have ha : 0 ≤ A := sum_nonneg fun d _ => mul_nonneg (by positivity) (pow_nonneg (hv d) _)
  let B := A^((p:ℝ)⁻¹)
  have hb : 0 ≤ B := rpow_nonneg ha _
  have bp : B ^ p = A := rpow_inv_natCast_pow ha hp.ne'
  have one (d : ℕ) (hd : d ∈ range n) : v d ≤ (u⁻¹)^d * B := by
    have e : (u^d * v d)^p ≤ B^p := by
      rw [bp, mul_pow, ← pow_mul, Nat.mul_comm d p, pow_mul, up]
      exact single_le_sum (f := fun j => 2^j * v j ^ p)
        (fun j _ => mul_nonneg (by positivity) (pow_nonneg (hv j) _)) hd
    rw [inv_pow, le_inv_mul_iff₀ (by positivity)]
    exact (pow_le_pow_iff_left₀ (mul_nonneg (pow_nonneg hu0.le _) (hv d)) hb hp.ne').mp e
  have bound : ∑ d ∈ range n, v d ≤ layers p * B := by
    refine (sum_le_sum one).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (geom_le (inv_nonneg.mpr hu0.le)
      (inv_lt_one_of_one_lt₀ hu) n) hb
  have h := pow_le_pow_left₀ (sum_nonneg fun d _ => hv d) bound p
  rwa [mul_pow, bp] at h

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- An almost surely finite span, with arbitrary dependence between depths.
`V d` measures the largest possible bush at depth d in the first host.
`L` is a uniform bound on the number of its attachment points per level. -/
theorem span_moment {Y : Ω → ℝ} {V : ℕ → Ω → ℝ} {p : ℕ} {L C r : ℝ}
    (hp : 0 < p) (hL : 0 ≤ L) (hC : 0 ≤ C) (hr : 0 ≤ r) (small : 2*r < 1)
    (hi : Integrable (fun ω => Y ω ^ p) μ) (hy : ∀ᵐ ω ∂μ, 0 ≤ Y ω)
    (hv : ∀ d, ∀ᵐ ω ∂μ, 0 ≤ V d ω)
    (iv : ∀ d, Integrable (fun ω => V d ω ^ p) μ)
    (cover : ∀ᵐ ω ∂μ, ∃ n, Y ω ≤ L * ∑ d ∈ range n, V d ω)
    (price : ∀ d, moment μ (V d) p ≤ C * r^d) :
    moment μ Y p ≤ (L * layers p)^p * (C * (1-2*r)⁻¹) := by
  let Z (d : ℕ) := fun ω => (2:ℝ)^d * V d ω ^ p
  let A := (L * layers p)^p
  have ha : 0 ≤ A := pow_nonneg (mul_nonneg hL (layers_pos hp).le) _
  have iz (d : ℕ) : Integrable (Z d) μ := (iv d).const_mul _
  let U (n : ℕ) := fun ω => A * ∑ d ∈ range n, Z d ω
  have isum (n : ℕ) : Integrable (fun ω => ∑ d ∈ range n, Z d ω) μ :=
    integrable_finsetSum _ fun i _ => iz i
  have iu (n : ℕ) : Integrable (U n) μ := (isum n).const_mul _
  refine integral_le_of_covered hi iu (hy.mono fun _ h => pow_nonneg h _) ?_ ?_ ?_
  · intro n
    filter_upwards [ae_all_iff.mpr hv] with ω hω
    exact mul_nonneg ha (sum_nonneg fun d _ =>
      mul_nonneg (by positivity) (pow_nonneg (hω d) _))
  · filter_upwards [ae_all_iff.mpr hv, hy, cover] with ω hw hY h
    obtain ⟨n, hn⟩ := h
    filter_upwards [eventually_ge_atTop n] with m hm
    have le := hn.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun d _ _ => hw d)) hL)
    refine (pow_le_pow_left₀ hY le p).trans ?_
    rw [mul_pow]
    change _ ≤ (L * layers p)^p * _
    rw [mul_pow, mul_assoc]
    exact mul_le_mul_of_nonneg_left (weighted_layers hp _ hw m) (pow_nonneg hL p)
  · intro n
    dsimp only [U]
    rw [integral_const_mul, integral_finsetSum _ fun i _ => iz i]
    apply mul_le_mul_of_nonneg_left _ ha
    refine le_trans (b := ∑ d ∈ range n, C * (2*r)^d) (sum_le_sum ?_) ?_
    · intro d _
      dsimp only [Z]
      rw [integral_const_mul, mul_pow, mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (price d) (by positivity)
    · rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (geom_le (by positivity) small n) hC

end PA.Growth
