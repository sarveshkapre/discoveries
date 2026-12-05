import A225132Bound
import A225132Convolution

namespace InverseThueMorse

open Finset PowerSeries Filter
open scoped Topology

noncomputable section

/-- The unsigned series starts at the Thue–Morse bit of index one. -/
def thueSeries : ℤ⟦X⟧ := mk fun n => (digitSum (n+1) % 2 : ℕ)

def inverseThue : ℤ⟦X⟧ := thueSeries.invOfUnit 1

/-- Zero-based coefficients: `a n` is entry `n+1` of OEIS A225132. -/
def a (n : ℕ) : ℤ := coeff n inverseThue

private theorem initial_bit : digitSum 1 % 2 = 1 := by decide +kernel

theorem inverse_spec : thueSeries * inverseThue = 1 := by
  apply mul_invOfUnit
  rw [← coeff_zero_eq_constantCoeff, thueSeries, coeff_mk]
  rw [zero_add, initial_bit]
  rfl

def scaledInverse (r : ℝ) : ℝ⟦X⟧ :=
  rescale (-r) (PowerSeries.map (Int.castRingHom ℝ) inverseThue)

theorem scaled_coeff (r : ℝ) (n : ℕ) :
    coeff n (scaledInverse r) = (-r)^n * (a n : ℝ) := by
  simp [scaledInverse, coeff_rescale, coeff_map, a]

theorem scaledInverse_spec (r : ℝ) : input r * scaledInverse r = 1 := by
  have hi : input r = rescale (-r) (PowerSeries.map (Int.castRingHom ℝ) thueSeries) := by
    apply PowerSeries.ext
    intro n
    rw [input, coeff_mk, coeff_rescale, coeff_map, thueSeries, coeff_mk]
    change (signedBit n : ℝ) * r^n =
      (-r)^n * (((digitSum (n+1) % 2 : ℕ) : ℤ) : ℝ)
    rw [signedBit, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    have hpow : (-r)^n = (-1 : ℝ)^n * r^n := by rw [← mul_pow, neg_one_mul]
    rw [hpow]
    ring
  rw [hi, scaledInverse, ← map_mul, ← map_mul, inverse_spec, map_one, map_one]

def difference (r : ℝ) : ℝ⟦X⟧ := (1-X) * scaledInverse r

theorem adjusted_mul_difference (r : ℝ) : adjusted r * difference r = p r := by
  unfold adjusted q difference
  calc
    _ = p r * ((geom * (1-X)) * (input r * scaledInverse r)) := by ac_rfl
    _ = _ := by rw [geom, mk_one_mul_one_sub_eq_one, scaledInverse_spec, mul_one, mul_one]

private theorem adjusted_zero (r : ℝ) : coeff 0 (adjusted r) = 1 := by
  have hp : productCoeff 0 = 1 := by decide +kernel
  rw [adjusted_coeff, sum_range_one, hp, Rat.cast_one, pow_zero, mul_one]

private theorem multiplier_bound (j : ℕ) : |(multiplier j : ℝ)| ≤ 1 := by
  by_cases hi : j ≤ 3
  · interval_cases j <;> norm_num [multiplier]
  · rw [multiplier_zero (by omega), Rat.cast_zero, abs_zero]
    norm_num

theorem difference_summable {r : ℝ} (hl : (left : ℝ) ≤ r)
    (hh : r ≤ (right : ℝ)) (hz : evaluated r = 0) :
    Summable fun n => |coeff n (difference r)| := by
  have h0 : 0 ≤ r := le_trans (by exact_mod_cast endpoints.1.le) hl
  have hw : (1 : ℝ) < (weight : ℝ) := by norm_num [weight]
  obtain ⟨hs, hb⟩ := adjusted_summable_bound hl hh hz
  apply summable_of_weighted_bound hw (B := 4)
  apply convolution_bound (h := fun n => coeff n (adjusted r))
    (p := fun n => coeff n (p r)) (by norm_num) (by positivity)
  · intro n
    have he := congrArg (coeff n) (adjusted_mul_difference r)
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ',
      adjusted_zero, one_mul, Nat.sub_zero, add_comm] at he
    exact he
  · intro n
    by_cases hn : n ≤ 3
    · simp only [p, coeff_mk, abs_mul, abs_of_nonneg (pow_nonneg h0 _)]
      calc
        _ ≤ 1 * (right : ℝ)^n * (weight : ℝ)^n := by
          gcongr
          exact multiplier_bound n
        _ ≤ _ := by interval_cases n <;> norm_num [right, weight]
    · norm_num [p, multiplier_zero (show 3 < n by omega)]
  · intro n
    exact (hs.sum_le_tsum (range n) (fun _ _ => by
      apply mul_nonneg (abs_nonneg _)
      exact pow_nonneg (by positivity) _)).trans hb.le

private theorem positive_sum_of_small_tail {f g : ℕ → ℝ} (hf0 : f 0 = 1)
    (hs : Summable g) (hb : (∑' n, g n) < 1/2) (htail_le : ∀ n, |f (n+1)| ≤ g n) :
    (Summable fun n => |f n|) ∧ 0 < ∑' n, f n := by
  have ht : Summable (fun n => |f (n+1)|) :=
    hs.of_nonneg_of_le (fun _ => abs_nonneg _) htail_le
  refine ⟨(summable_nat_add_iff 1).mp ht, ?_⟩
  have htail : Summable (fun n => f (n+1)) := by
    apply summable_norm_iff.mp
    simpa only [Real.norm_eq_abs] using ht
  rw [((summable_nat_add_iff 1).mp htail).tsum_eq_zero_add, hf0]
  have ha : |∑' i : ℕ, f (i+1)| ≤ ∑' i, |f (i+1)| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
      (f := fun n => f (n+1)) (by simpa only [Real.norm_eq_abs] using ht)
  have hh' := Summable.tsum_le_tsum htail_le ht hs
  linarith [(abs_le.mp (ha.trans (hh'.trans hb.le))).1]

private theorem adjusted_positive_sum {r : ℝ} (hl : (left : ℝ) ≤ r)
    (hh : r ≤ (right : ℝ)) (hz : evaluated r = 0) :
    (Summable fun n => |coeff n (adjusted r)|) ∧ 0 < ∑' n, coeff n (adjusted r) := by
  obtain ⟨hs, hb⟩ := adjusted_summable_bound hl hh hz
  refine positive_sum_of_small_tail (adjusted_zero r) hs hb fun n => ?_
  unfold adjustedWeight
  conv_lhs => rw [← mul_one |coeff (n+1) (adjusted r)|]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact one_le_pow₀ (by norm_num [weight])

private theorem p_positive_sum {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    0 < ∑' n, coeff n (p r) := by
  rw [tsum_eq_sum (s := range 4)]
  · simp only [p, coeff_mk]
    norm_num [sum_range_succ, multiplier]
    nlinarith [pow_nonneg h0 3, pow_le_one₀ h0 h1.le (n := 2)]
  · intro n hn
    simp [p, multiplier_zero (show 3 < n by have := not_lt.mp (fun h => hn (mem_range.mpr h)); omega)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
theorem scaled_limit {r : ℝ} (hl : (left : ℝ) ≤ r) (hh : r ≤ (right : ℝ)) (hz : evaluated r = 0) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n => coeff n (scaledInverse r)) atTop (𝓝 L) := by
  have h0 : 0 ≤ r := le_trans (by exact_mod_cast endpoints.1.le) hl
  have h1 : r < 1 := hh.trans_lt (by exact_mod_cast endpoints.2.2.2.2)
  have hV := difference_summable hl hh hz
  obtain ⟨hH, hhpos⟩ := adjusted_positive_sum hl hh hz
  have hmul := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (f := fun n => coeff n (adjusted r)) (g := fun n => coeff n (difference r))
    (by simpa only [Real.norm_eq_abs] using hH) (by simpa only [Real.norm_eq_abs] using hV)
  have he : (∑' n, coeff n (adjusted r)) * (∑' n, coeff n (difference r)) =
      ∑' n, coeff n (p r) := by
    simp_rw [← coeff_mul, adjusted_mul_difference] at hmul
    exact hmul
  have hvs : Summable (fun n => coeff n (difference r)) :=
    summable_norm_iff.mp (by simpa only [Real.norm_eq_abs] using hV)
  refine ⟨∑' n, coeff n (difference r), ?_, ?_⟩
  · exact pos_of_mul_pos_right (he ▸ p_positive_sum h0 h1) hhpos.le
  · have hp (n : ℕ) : ∑ i ∈ range (n+1), coeff i (difference r) =
        coeff n (scaledInverse r) := by
      rw [← coeff_geom_mul, difference, mul_comm (1-X), mul_assoc, mul_comm (1-X),
        geom, mk_one_mul_one_sub_eq_one, mul_one]
    simpa only [hp, Function.comp_def] using
      (hvs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2500000 in
/-- Kimberling's inverse Thue–Morse ratio limit, with strict decimal bounds. -/
theorem ratio_limit :
    ∃ L : ℝ, -(1405177106053/10^12 : ℝ) < L ∧ L < -(1405177106052/10^12 : ℝ) ∧
      Tendsto (fun n => (a (n+1) : ℝ) / (a n : ℝ)) atTop (𝓝 L) := by
  obtain ⟨r, hl, hh, hz⟩ := root_exists
  have hi : (0 : ℝ) < (rootLeft : ℝ) := by exact_mod_cast endpoints.1.trans endpoints.2.1
  have hr : 0 < r := hi.trans hl
  obtain ⟨L, hL, hlim⟩ := scaled_limit
    ((show (left : ℝ) < (rootLeft : ℝ) by exact_mod_cast endpoints.2.1).trans hl).le
    (hh.trans (show (rootRight : ℝ) < (right : ℝ) by exact_mod_cast endpoints.2.2.2.1)).le hz
  refine ⟨-r⁻¹, ?_, ?_, ?_⟩
  · have hb := inv_lt_inv₀ hr hi |>.mpr hl
    norm_num [rootLeft] at hb
    linarith
  · have hb := inv_lt_inv₀ (hr.trans hh) hr |>.mpr hh
    norm_num [rootRight] at hb
    linarith
  · have hquot := (hlim.comp (tendsto_add_atTop_nat 1)).div hlim hL.ne'
    have hscaled := hquot.const_mul (-r⁻¹)
    rw [div_self hL.ne', mul_one] at hscaled
    convert hscaled using 1
    ext n
    change (a (n+1) : ℝ) / (a n : ℝ) = -r⁻¹ *
      (coeff (n+1) (scaledInverse r) / coeff n (scaledInverse r))
    rw [scaled_coeff, scaled_coeff, pow_succ]
    by_cases ha : (a n : ℝ) = 0
    · simp [ha]
    · field_simp [hr.ne', ha]

#print axioms ratio_limit

end
end InverseThueMorse
