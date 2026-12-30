module

public import QuetModulus

@[expose] public section

/-!
# The forcing after the change of clock

The weighted integral of the shifted profile approximates the discrete
background. What remains is a centered wave, a constant and an error
that decays as the eighth root of the argument grows.
-/

namespace Quet
open Real Filter Topology Set intervalIntegral
noncomputable section

lemma clock_jacobian {t : ℝ} (ht : 1 ≤ t) :
    |4*(2*t*profile t) - 2*((lin ∘ clock) t*tick t)| ≤ 8*√t * |profile t| := by
  have hp := Real.one_le_sqrt.mpr ht
  have hs := Real.sq_sqrt (show 0 ≤ t by linarith)
  have hr : 0 < √t := by linarith
  have hh : |8*t - 2*clock t*tick t| ≤ 8*√t := by
    rw [tick,clock,abs_le]
    constructor <;> field_simp <;> linarith only [hs,hp,ht,show √t ≤ t by nlinarith]
  have he : (lin ∘ clock) t = profile t * clock t := (rate_mul (clock_ge ht)).symm
  rw [he,show 4*(2*t*profile t) - 2*(profile t*clock t*tick t) =
    (8*t - 2*clock t*tick t)*profile t by ring,abs_mul]
  exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)

lemma profile_avg {v : ℝ} (hv : 1 ≤ v) :
    v^2 * Means.avg 2 profile v = ∫ t in (1:ℝ)..v, 2*t*profile t := by
  have hp : 0 < v := by linarith
  rw [Means.avg,ite_eq_left hp,Real.rpow_two,mul_div_cancel₀ _ (by positivity)]
  norm_num

lemma profile_integrable {v : ℝ} (hv : 1 ≤ v) :
    IntervalIntegrable (fun t : ℝ => 2*t*profile t) MeasureTheory.volume 1 v := by
  have hp : 0 < v := by linarith
  have hh := Means.integrable 2 profile_regular hp
  norm_num at hh
  exact hh

namespace Aligned
variable {x C : ℝ} {p j : ℕ} (h : Aligned x p j)
include h

lemma integral_shift (hc : Envelope C) :
    |4*x*Means.avg 2 profile (√x) - 2*(∫ t in clock 1..clock (√x), lin t)| ≤
      64*coef C*budget p := by
  have hv := h.ge_root
  have hi : IntervalIntegrable (fun t => (lin ∘ clock) t * tick t)
      MeasureTheory.volume 1 (√x) :=
    ((lin_continuous.comp clock_cont).continuousOn.mul (tick_cont hv)).intervalIntegrable
  have hf := profile_integrable hv
  have hh : |∫ t in (1:ℝ)..(√x), (4*(2*t*profile t)-2*((lin ∘ clock) t*tick t))| ≤
      (32*coef C*√p*fourth p)*(√x-1) := by
    rw [← Real.norm_eq_abs,← abs_of_nonneg (sub_nonneg.mpr hv)]
    apply norm_integral_le_of_norm_le_const
    intro t ht
    rw [uIoc_of_le hv] at ht
    rw [Real.norm_eq_abs]
    have hp : √t ≤ 2*√p := by
      nlinarith [ht.2,h.lower,h.one,Real.sqrt_nonneg (p:ℝ),Real.sq_sqrt h.pos.le,
        Real.sq_sqrt (show 0 ≤ t by linarith [ht.1])]
    exact (clock_jacobian ht.1.le).trans ((mul_le_mul
      (by linarith : 8*√t ≤ 16*√p) (h.estimate hc ht.1.le ht.2)
      (abs_nonneg _) (by positivity)).trans_eq (by ring))
  rw [integral_sub (hf.const_mul 4) (hi.const_mul 2),integral_const_mul,
    integral_const_mul,clock_integral hv lin_continuous,← profile_avg hv,h.sq,← mul_assoc] at hh
  have hp := hc.coef_pos
  have ht := fourth_pos p
  exact hh.trans ((mul_le_mul_of_nonneg_left (by linarith [h.lower] : √x-1 ≤ 2*p)
    (by positivity)).trans_eq (by unfold budget; ring))

lemma integral_discrete :
    |(∫ t in clock 1..clock (√x), lin t) - partialSum remainder p| ≤
      80000*budget p := by
  have hu := clock_ge h.ge_root
  have hr : (clock (√x)) ≤ ((6*p:ℕ):ℝ) := by push_cast; exact h.shifted_bound
  have hp : (p:ℝ) ≤ ((6*p:ℕ):ℝ) := by exact_mod_cast (show p ≤ 6*p by omega)
  have hs : √((6*p:ℕ):ℝ) ≤ 3*√p := by
    have hy := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (6*p))
    push_cast at hy ⊢
    nlinarith [Real.sq_sqrt h.pos.le,Real.sqrt_nonneg (p:ℝ),h.pos]
  have ht := lin_int_bound h.pos.le (show 0 ≤ clock (√x) by linarith) hp hr
  have hb : |∫ t in (p:ℝ)..clock (√x), lin t| ≤ 78840*budget p := by
    exact ht.trans ((mul_le_mul (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 6)) (by positivity))
      h.aligned_distance (abs_nonneg _) (by positivity)).trans_eq (by
        push_cast; unfold budget; ring))
  have hz : |∫ t in (0:ℝ)..clock 1, lin t| ≤ 108 := by
    have hv := clock_hi (le_refl 1)
    have hh := lin_int_bound (r := 3) le_rfl (clock_pos zero_lt_one).le (by norm_num)
      (show clock 1 ≤ ((3:ℕ):ℝ) by push_cast; linarith)
    rw [sub_zero,abs_of_pos (clock_pos zero_lt_one)] at hh
    push_cast at hh
    have hi : √(3:ℝ) ≤ 2 := by norm_num [Real.sqrt_le_iff]
    nlinarith [clock_pos zero_lt_one]
  have h1 := integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (lin_continuous.intervalIntegrable 0 (clock 1)) (lin_continuous.intervalIntegrable _ (clock (√x)))
  have h2 := integral_add_adjacent_intervals (μ := MeasureTheory.volume)
    (lin_continuous.intervalIntegrable 0 p) (lin_continuous.intervalIntegrable _ (clock (√x)))
  rw [lin_trapezoid] at h2
  have he := remainder_crude p
  have hw := one_le_mul_of_one_le_of_one_le h.one (Real.one_le_sqrt.mpr h.one)
  rw [abs_le] at he hb hz ⊢
  constructor <;> linarith only [he,hb,hz,h1,h2,hw,budget_large h.one]

lemma average_to_background (hc : Envelope C) :
    |Means.avg 2 profile (√x) - background p + 1/3| * fourth p ≤ 104*coef C + 161000 := by
  have h1 := h.integral_shift hc
  have h2 := h.integral_discrete
  have h3 := lag_asymptotic h.block.positive
  have hp := hc.coef_pos
  have ht := fourth_pos p
  have h4 := Means.avg_bound (by norm_num : (0:ℝ) < 2) profile_regular h.ge_root
    (by positivity : 0 ≤ 2*coef C*fourth p) (fun _ hy => h.estimate hc hy.1 hy.2)
  have h5 : |((p:ℝ)^2-4*x)*Means.avg 2 profile (√x)| ≤ 40*coef C*budget p := by
    rw [abs_mul]
    exact (mul_le_mul h.area h4 (abs_nonneg _) (by positivity)).trans_eq (by unfold budget; ring)
  have hu : 0 < budget p := by
    have hi := h.pos
    have hj : 0 < fourth p := by linarith [fourth_ge h.one]
    unfold budget
    positivity
  have he : (p:ℝ)^2*background p = 2*partialSum remainder p + lagEnergy p := by
    rw [background,backgroundNum,mul_div_cancel₀ _ (pow_ne_zero 2 h.pos.ne')]
  apply le_of_mul_le_mul_right _ hu
  rw [mul_assoc,mul_comm (fourth p),budget_mul,← abs_of_nonneg (sq_nonneg (p:ℝ)),← abs_mul]
  rw [abs_le] at h1 h2 h3 h5 ⊢
  constructor <;> linarith only [h1,h2,h3,h5,he,hu]

end Aligned

def signal (x : ℝ) := profile x + Means.cut 2 profile (√x)
def noise (x : ℝ) := signal x - ripple x + 1/18
def allowance (C : ℝ) : ℝ := 202000+108*C+104*coef C

lemma Envelope.allowance_pos {C : ℝ} (hc : Envelope C) : 0 < allowance C := by
  unfold allowance
  linarith only [hc.coef_pos,hc.pos]

lemma signal_regular : Means.Regular signal :=
  profile_regular.add (Means.pull_regular (Means.cut_regular 2 profile_regular))

lemma noise_regular : Means.Regular noise :=
  (signal_regular.sub ripple_cont.continuousOn).add continuousOn_const

lemma Aligned.noise_small {x C : ℝ} {p j : ℕ} (h : Aligned x p j) (hc : Envelope C) :
    |noise x| * fourth p ≤ allowance C := by
  have hh := h.average_to_background hc
  have hi := h.initial_error
  have ht := h.parent_error
  have hw := wave_at_floor (clock_ge h.ge) h.block
  have hd := h.block.defect_bound hc
  have hz : 0 < fourth p := by linarith [fourth_ge h.one]
  rw [le_div_iff₀ hz] at hd
  rw [defect] at hd
  rw [← abs_of_pos hz,← abs_mul] at hi ht hw hh hd ⊢
  rw [abs_le] at hi ht hw hh hd ⊢
  unfold noise signal Means.cut ripple centered allowance
  constructor <;> linarith only [hh,hi,ht,hw,hd]

/-- The error is uniform, including values just to either side of a switch. -/
theorem noise_decay {x C : ℝ} (hc : Envelope C) (hx : 1 ≤ x) :
    |noise x| * x^(1/8:ℝ) ≤ 2 * allowance C := by
  obtain ⟨p,j,h⟩ := aligned_exists hx
  have he : x^(1/8:ℝ) = √(√(√x)) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,
      ← Real.rpow_mul h.nonneg,← Real.rpow_mul h.nonneg]
    norm_num
  have ht : √(√x) ≤ 2*√p := by
    nlinarith [h.lower,Real.sqrt_nonneg (p:ℝ),Real.sq_sqrt h.pos.le,
      Real.sq_sqrt (Real.sqrt_nonneg x),h.pos]
  have hs : x^(1/8:ℝ) ≤ 2*fourth p := by
    rw [he]
    nlinarith [fourth_pos p,fourth_sq p,Real.sq_sqrt (Real.sqrt_nonneg (√x)),Real.sqrt_nonneg (p:ℝ)]
  linarith only [mul_le_mul_of_nonneg_left hs (abs_nonneg (noise x)),h.noise_small hc]

end
end Quet
