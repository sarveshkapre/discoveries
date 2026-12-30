module

public import QuetInterpolation

@[expose] public section

/-!
# The upper bound for the full remainder

Move the discrete block operator onto the interpolant. The three errors below
come from rounding the argument, moving an endpoint in the integral and
moving the point of evaluation in the product.
-/

namespace Quet
open Real Filter Topology Set intervalIntegral Asymptotics
noncomputable section

lemma endpoint_control {p : ℕ} (hp : (1:ℝ) ≤ p) {u : ℝ}
    (hu : 0 ≤ u) (hu' : u ≤ 4*p) (hup : |u-p| ≤ 9*√p) :
    |(∫ t in (2:ℝ)..u, lin t) - partialSum remainder p| ≤ 500*(p:ℝ)^2 ∧
    |u*lin u - p*remainder p| ≤ 500*(p:ℝ)^2 := by
  have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) p)
  have hsq : √(p:ℝ) ≤ p := by nlinarith
  have he : √(((4*p:ℕ):ℝ)) = 2*√p := by
    push_cast
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num) |>.2
      (show (4:ℝ) = 2^2 by norm_num)]
  have hr : p ≤ 4*p := by omega
  have hpr : (p:ℝ) ≤ ((4*p:ℕ):ℝ) := by exact_mod_cast hr
  have hur : u ≤ ((4*p:ℕ):ℝ) := by push_cast; assumption
  have hs' := congrArg (fun t => (p:ℝ)*t) hs
  have hb := remainder_crude p
  constructor
  · have hz : |∫ t in (0:ℝ)..2, lin t| ≤ 48 := by
      have ht := lin_int_bound (r := 2) le_rfl (by norm_num : (0:ℝ) ≤ 2)
        (by norm_num) (by norm_num)
      have h2 : √(2:ℝ) ≤ 2 := by norm_num [Real.sqrt_le_iff]
      norm_num at ht
      linarith
    have hi := (lin_int_bound (Nat.cast_nonneg _) hu hpr hur).trans
      (mul_le_mul_of_nonneg_left hup (by positivity))
    rw [he,Nat.cast_mul,Nat.cast_ofNat] at hi
    have h1 := integral_add_adjacent_intervals (μ := MeasureTheory.volume) (lin_continuous.intervalIntegrable 0 2)
      (lin_continuous.intervalIntegrable _ u)
    have h2 := integral_add_adjacent_intervals (μ := MeasureTheory.volume) (lin_continuous.intervalIntegrable 0 p)
      (lin_continuous.intervalIntegrable _ u)
    rw [lin_trapezoid] at h2
    rw [abs_le] at hb hi hz ⊢
    have h3 : √(p:ℝ)*p ≤ (p:ℝ)^2 := by nlinarith
    have h4 : 1 ≤ (p:ℝ)^2 := by nlinarith
    constructor <;> linarith only [hb,hi,hz,h1,h2,h3,h4,hs']
  · have hi := (lin_distance hr hu hur).trans (mul_le_mul_of_nonneg_left hup (by positivity))
    rw [he] at hi
    have hz := mul_le_mul hu' hi (abs_nonneg _) (by positivity)
    rw [← abs_of_nonneg hu, ← abs_mul, abs_of_nonneg hu] at hz
    have ht := mul_le_mul hup hb (abs_nonneg _) (by positivity)
    rw [← abs_mul] at ht
    rw [abs_le] at hz ht ⊢
    constructor <;> linarith only [hz,ht,hs',sq_nonneg (p:ℝ)]

lemma rounding_error {x : ℝ} {n : ℕ} (hn : (1:ℝ) ≤ n) (hx : (n:ℝ) ≤ 2*x)
    (hx' : 2*x < (n:ℝ)+1) :
    |lin (2*x) - remainder n| ≤ 12*n ∧ |2*√x-root n| ≤ 2 := by
  have h0 : 0 ≤ x := by linarith
  constructor
  · have he : |2*x-n| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    have hi := (lin_distance (Nat.le_succ n) (show 0 ≤ 2*x by linarith)
      (by push_cast; linarith)).trans (mul_le_mul_of_nonneg_left he (by positivity))
    rw [Nat.cast_succ] at hi
    have h1 : √((n:ℝ)+1) ≤ 2*n := by
      rw [Real.sqrt_le_iff]
      constructor <;> nlinarith
    linarith
  · have h1 := Real.sq_sqrt h0
    have h2 := root_sq n
    have h3 := root_nonneg n
    have h4 := Real.sqrt_nonneg x
    rw [abs_le]
    constructor
    · nlinarith
    nlinarith [mul_nonneg h4 h3]

lemma forcing {x : ℝ} (hx : 1 ≤ x) : |scaled x + Means.cut 2 scaled (√x)| ≤ 6400 := by
  let n := ⌊2*x⌋₊
  have h1 : (n:ℝ) ≤ 2*x := Nat.floor_le (by linarith)
  have h2 : 2*x < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hn : (1:ℝ) ≤ n := by linarith
  obtain ⟨p,j,h⟩ := block_cover (show 1 ≤ n by exact_mod_cast hn)
  obtain ⟨hi,ht⟩ := rounding_error hn h1 h2
  have hu : 0 ≤ 2*√x := by positivity
  have hu' : 2*√x ≤ 4*p := by linarith [(abs_le.mp ht).2, h.root_le, h.one_le]
  have hup : |2*√x-p| ≤ 9*√p := by
    refine (abs_sub_le _ (root n) _).trans ?_
    rw [abs_sub_comm (root n)]
    linarith only [h.index_error, ht, Real.one_le_sqrt.mpr h.one_le]
  obtain ⟨hb,hc⟩ := endpoint_control h.one_le hu hu' hup
  have he := h.remainder_error
  rw [transfer] at he
  apply le_of_mul_le_mul_left _ (show 0 < 2*x by linarith)
  rw [← abs_of_pos (show 0 < 2*x by linarith),← abs_mul,
    abs_of_pos (show 0 < 2*x by linarith),scaled_eq hx]
  rw [abs_le] at hi hb hc he ⊢
  constructor <;> linarith only [hi,hb,hc,he,h1,h.index_sq,hx]

/-- The entire convergent series misses by at most one linear unit per scale,
up to a universal constant. -/
theorem sharp_upper : remainder =O[atTop] (fun n : ℕ => (n:ℝ)*log (log n)) := by
  obtain ⟨C,hc,h⟩ := Means.loglog_bound scaled_regular (by norm_num) (fun _ hx => forcing hx)
  apply IsBigO.of_bound (2*C)
  have ht := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_ge_atTop 4, ht.eventually (eventually_ge_atTop 1)] with n hn hl
  change 1 ≤ log (log (n:ℝ)) at hl
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  have he : log (log ((n:ℝ)/2)) ≤ log (log (n:ℝ)) :=
    Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by positivity) (by linarith))
  have hw : Means.levels ((n:ℝ)/2) ≤ 2*log (log (n:ℝ)) := by
    unfold Means.levels
    linarith only [hl,max_le (show 0 ≤ log (log (n:ℝ)) by linarith) he]
  have hh := h ((n:ℝ)/2) (by linarith)
  rw [scaled,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), lin_cast,abs_div,abs_of_pos hp] at hh
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ C * (2 * log (log (n:ℝ))) * n := (div_le_iff₀ hp).mp
      (hh.trans (mul_le_mul_of_nonneg_left hw hc.le))
    _ = 2*C*((n:ℝ)*log (log (n:ℝ))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)

end
end Quet
