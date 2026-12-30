module

public import QuetCascade

@[expose] public section

/-!
# From integer values to a continuous function

Interpolate the infinite remainder itself. Consecutive values differ by at
most a constant times √n. This is just enough to move a block index to
the nearest real square-root argument without changing the order of the forcing.
-/

namespace Quet
open Real Filter Topology Set Finset intervalIntegral

noncomputable section

lemma seriesPart_step {i r : ℕ} (hi : i < r) :
    |seriesPart (i+1) - seriesPart i| ≤ 2 * √r := by
  have h1 : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  apply le_of_tendsto (((approx_limit (i+1)).sub (approx_limit i)).abs)
  apply Eventually.of_forall
  intro m
  simp only [approx, ← sum_sub_distrib]
  have he (k : ℕ) : |term k (i+1) - term k i| ≤ |coeff k| * (2 * √r) := by
    rw [term,term,← mul_sub,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hs : 0 < exponent k - 1 := sub_pos.mpr (exponent_gt k)
    have h2 := rpow_change_bound (x := ((i+1:ℕ):ℝ)) (y := (i:ℝ)) hs
      (by positivity) (by positivity) (by exact_mod_cast hi : ((i+1:ℕ):ℝ) ≤ (r:ℝ))
      (by exact_mod_cast hi.le)
    rw [sub_add_cancel,Nat.cast_add,Nat.cast_one,add_sub_cancel_left,abs_one,one_mul] at h2
    have hb : (r:ℝ)^(exponent k-1) ≤ √r := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le h1 (by linarith [exponent_le k])
    push_cast
    apply h2.trans
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul hb (by linarith [exponent_le k]) (by linarith [exponent_gt k]) (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (s := range m) (fun k _ => he k)).trans ?_)
  rw [← sum_mul]
  exact mul_le_of_le_one_left (by positivity) (coeff_mass_le m)

lemma gap_step_bound {i r : ℕ} (hi : i < r) :
    |gap (i+1) - gap i| ≤ 4 * √r := by
  have h1 : (1:ℝ) ≤ √r := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ r by omega))
  rcases i with _|i
  · norm_num [gap]; linarith
  generalize hi' : i+1 = k at *
  have hp : 1 ≤ k := by omega
  have hl := lag_sq hp
  have hle : (k:ℝ) ≤ r := by exact_mod_cast hi.le
  have hsq := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) r)
  have hu : (k:ℝ) - inc k ≤ 3*√r := by nlinarith
  have hc : (inc k:ℝ) ≤ k := by exact_mod_cast inc_le_self hp
  rw [gap,gap,step hp]
  push_cast
  rw [abs_le]
  constructor <;> linarith

lemma remainder_step {i r : ℕ} (hi : i < r) :
    |remainder (i+1) - remainder i| ≤ 6 * √r := by
  rw [remainder,remainder,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (gap_step_bound hi) (seriesPart_step hi)).trans_eq
    (by ring))

lemma remainder_distance {p q r : ℕ} (hp : p ≤ r) (hq : q ≤ r) :
    |remainder p - remainder q| ≤ 6 * √r * |(p:ℝ) - q| := by
  suffices ∀ i k : ℕ, i ≤ k → k ≤ r →
      |remainder k - remainder i| ≤ 6 * √r * |(k:ℝ) - i| by
    rcases le_total p q with h|h
    · rw [abs_sub_comm,abs_sub_comm (p:ℝ)]
      exact this p q h hq
    exact this q p h hp
  intro i k h
  induction k,h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    intro hr
    have h1 := remainder_step hr
    have h2 := ih (by omega)
    have hki : (i:ℝ) ≤ k := by exact_mod_cast hk
    rw [abs_of_nonneg (sub_nonneg.mpr hki)] at h2
    rw [Nat.cast_succ,abs_of_nonneg (show 0 ≤ (k:ℝ)+1-i by linarith)]
    exact (abs_sub_le (remainder (k+1)) (remainder k) (remainder i)).trans (by linarith)

lemma remainder_crude (p : ℕ) : |remainder p| ≤ 6*√p*(p:ℝ) := by
  simpa using remainder_distance (le_refl p) (Nat.zero_le p)

/-- Polygonal interpolation. Values below zero will play no role. -/
def lin (x : ℝ) : ℝ :=
  let k := ⌊x⌋₊
  remainder k + (x-k)*(remainder (k+1)-remainder k)

@[simp] lemma lin_cast (k : ℕ) : lin k = remainder k := by simp [lin]

lemma lin_cell (k : ℕ) {x : ℝ} (hx : x ∈ Icc (k:ℝ) (k+1)) :
    lin x = remainder k + (x-k)*(remainder (k+1)-remainder k) := by
  rcases hx.2.eq_or_lt with h|h
  · rw [h,← Nat.cast_succ,lin_cast,Nat.cast_succ]
    ring
  have hx' := (Nat.cast_nonneg k).trans hx.1
  simp only [lin, (Nat.floor_eq_iff hx').mpr ⟨hx.1,h⟩]

lemma lin_continuous : Continuous lin := by
  have hh (m : ℕ) : ContinuousOn lin (Iic (m:ℝ)) := by
    induction m with
    | zero =>
      rw [Nat.cast_zero]
      apply ContinuousOn.congr (f := fun x : ℝ => x * remainder 1) (by fun_prop)
      intro x hx
      simp [lin, Nat.floor_of_nonpos (show x ≤ 0 from hx)]
    | succ m ih =>
      have hh : ContinuousOn lin (Icc (m:ℝ) (m+1)) :=
        ContinuousOn.congr (f := fun x : ℝ =>
          remainder m + (x-m)*(remainder (m+1)-remainder m))
          (by fun_prop) (fun _ hx => lin_cell m hx)
      rw [Nat.cast_succ,← Iic_union_Icc_eq_Iic (show (m:ℝ) ≤ m+1 by linarith)]
      exact ih.union_of_isClosed hh isClosed_Iic isClosed_Icc
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨m,hm⟩ := exists_nat_gt x
  exact (hh m).continuousAt (Iic_mem_nhds hm)

lemma lin_trapezoid (m : ℕ) :
    ∫ t in (0:ℝ)..(m:ℝ), lin t = partialSum remainder m - remainder m/2 := by
  induction m with
  | zero => simp [partialSum]
  | succ m ih =>
    have h : ∫ t in (m:ℝ)..(m+1:ℝ), lin t = (remainder m + remainder (m+1))/2 := by
      have hz : (m:ℝ) ≤ m+1 := by linarith
      rw [integral_congr (g := fun x => remainder m + (x-(m:ℝ))*
          (remainder (m+1)-remainder m)) (by
            rw [uIcc_of_le hz]; exact fun _ hx => lin_cell _ hx)]
      rw [integral_add (g := fun x => (x-(m:ℝ))*(remainder (m+1)-remainder m))
        (continuous_const.intervalIntegrable _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
        integral_mul_const, integral_sub (f := fun t => t) (continuous_id.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _), integral_id, integral_const, integral_const,
        smul_eq_mul, smul_eq_mul]
      ring
    rw [Nat.cast_succ,← integral_add_adjacent_intervals (lin_continuous.intervalIntegrable _ (m:ℝ))
      (lin_continuous.intervalIntegrable _ _), ih, h, partialSum_succ]
    ring

lemma lin_distance {p r : ℕ} (hp : p ≤ r) {x : ℝ} (hx : 0 ≤ x) (hr : x ≤ r) :
    |lin x - remainder p| ≤ 6 * √r * |x-p| := by
  let k := ⌊x⌋₊
  have h0 : (k:ℝ) ≤ x := Nat.floor_le hx
  have h1 : x < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk : k ≤ r := Nat.floor_le_of_le hr
  rw [lin_cell k ⟨h0,h1.le⟩]
  rcases hk.eq_or_lt with h|h
  · have he : x = (k:ℝ) := le_antisymm (by rwa [h]) h0
    rw [he,sub_self,zero_mul,add_zero]
    exact remainder_distance hk hp
  have h2 := remainder_step h
  rcases le_or_gt p k with hpk|hpk
  · have hp' : (p:ℝ) ≤ k := by exact_mod_cast hpk
    have h3 := remainder_distance hk hp
    rw [abs_of_nonneg (sub_nonneg.mpr hp')] at h3
    have hs := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h0)
    rw [← abs_of_nonneg (sub_nonneg.mpr h0),← abs_mul,abs_of_nonneg (sub_nonneg.mpr h0)] at hs
    rw [abs_of_nonneg (sub_nonneg.mpr (hp'.trans h0))]
    rw [abs_le] at hs h3 ⊢
    constructor <;> linarith only [h3,hs]
  · have hp' : (k:ℝ)+1 ≤ p := by exact_mod_cast hpk
    have h3 := remainder_distance (show k+1 ≤ r from h) hp
    rw [Nat.cast_succ,abs_of_nonpos (sub_nonpos.mpr hp')] at h3
    have hs := mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr h1.le)
    have ht := abs_mul ((k:ℝ)+1-x) (remainder (k+1) - remainder k)
    rw [abs_of_nonneg (sub_nonneg.mpr h1.le)] at ht
    rw [← ht] at hs
    rw [abs_of_nonpos (sub_nonpos.mpr (h1.le.trans hp'))]
    rw [abs_le] at hs h3 ⊢
    constructor <;> linarith only [h3,hs]

lemma lin_crude {r : ℕ} {x : ℝ} (hx : 0 ≤ x) (hr : x ≤ r) :
    |lin x| ≤ 6 * √r * (r:ℝ) := by
  have h := lin_distance (Nat.zero_le r) hx hr
  simpa only [remainder_zero,sub_zero,Nat.cast_zero,abs_of_nonneg hx] using
    h.trans (mul_le_mul_of_nonneg_left
      (show |x-((0:ℕ):ℝ)| ≤ r by simpa [abs_of_nonneg hx] using hr) (by positivity))

lemma lin_int_bound {r : ℕ} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu' : u ≤ r) (hv' : v ≤ r) :
    |∫ t in u..v, lin t| ≤ 6 * √r * (r:ℝ) * |v-u| := by
  rw [← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  intro x hx
  rw [Real.norm_eq_abs]
  exact lin_crude ((le_min hu hv).trans hx.1.le) (hx.2.trans (max_le hu' hv'))

/-- Scaling by two places the change of scale exactly at the square root. -/
def scaled (x : ℝ) := lin (2*x)/(2*x)

lemma scaled_regular : Means.Regular scaled := by
  unfold scaled
  apply ContinuousOn.div
  · exact (lin_continuous.comp (continuous_const.mul continuous_id')).continuousOn
  · fun_prop
  intro x hx
  exact (mul_pos (by norm_num) (show 0 < x from hx)).ne'

lemma scaled_eq {x : ℝ} (hx : 1 ≤ x) :
    2*x * (scaled x + Means.cut 2 scaled (√x)) =
    lin (2*x) - (∫ t in (2:ℝ)..2*√x, lin t) + (2*√x)*lin (2*√x)/2 := by
  have hxp : 0 < x := by linarith
  have hs : 0 < √x := by positivity
  have he : (∫ t in (1:ℝ)..√x, (2:ℝ)*t^((2:ℝ)-1)*scaled t) =
      (2:ℝ)⁻¹ * (∫ t in (2:ℝ)..2*√x, lin t) := by
    have hi := integral_comp_mul_left (a := 1) (b := √x) lin (by norm_num : (2:ℝ) ≠ 0)
    rw [mul_one, smul_eq_mul] at hi
    rw [← hi]
    apply integral_congr
    intro t ht
    have ht' : 0 < t := Means.pos_interval hs ht
    norm_num [scaled]
    field_simp
  rw [Means.cut, Means.avg, ite_eq_left hs,he, Real.rpow_two, Real.sq_sqrt hxp.le,scaled,scaled]
  field_simp
  nlinarith only [congrArg (fun t : ℝ => t * lin (2*√x)) (Real.sq_sqrt hxp.le)]

end
end Quet
