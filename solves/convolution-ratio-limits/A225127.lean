import A225127Series
import A225132Convolution

namespace InverseNonprimes

open Finset PowerSeries Filter
open scoped Topology

noncomputable section

/-- The ordinary generating function of the positive nonprimes, starting with one. -/
def nonprimeSeries : ℤ⟦X⟧ := mk fun n => (d n : ℤ)

def inverseSeries : ℤ⟦X⟧ := nonprimeSeries.invOfUnit 1

/-- Coefficient n is term n+1 in OEIS A225127. -/
def a (n : ℕ) : ℤ := coeff n inverseSeries

theorem inverse_spec : nonprimeSeries * inverseSeries = 1 := by
  apply mul_invOfUnit
  rw [← coeff_zero_eq_constantCoeff, nonprimeSeries, coeff_mk, d_zero]
  rfl

def scaledInverse (r : ℝ) : ℝ⟦X⟧ :=
  rescale (-r) (PowerSeries.map (Int.castRingHom ℝ) inverseSeries)

theorem scaled_coeff (r : ℝ) (n : ℕ) :
    coeff n (scaledInverse r) = (-r)^n * (a n : ℝ) := by
  simp [scaledInverse, coeff_rescale, coeff_map, a]

theorem scaledInverse_spec (r : ℝ) : input r * scaledInverse r = 1 := by
  have hi : input r = rescale (-r) (PowerSeries.map (Int.castRingHom ℝ) nonprimeSeries) := by
    apply PowerSeries.ext
    intro n
    rw [input, coeff_mk, coeff_rescale, coeff_map, nonprimeSeries, coeff_mk]
    change term r n = (-r)^n * (↑(d n : ℤ) : ℝ)
    rw [Int.cast_natCast, term_eq_scaled]
  rw [hi, scaledInverse, ← map_mul, ← map_mul, inverse_spec, map_one, map_one]

def difference (r : ℝ) : ℝ⟦X⟧ := (1-X) * scaledInverse r

theorem adjusted_mul_difference (r : ℝ) : adjusted r * difference r = p r := by
  unfold adjusted q difference
  calc
    _ = p r * ((geom * (1-X)) * (input r * scaledInverse r)) := by ac_rfl
    _ = _ := by rw [geom, mk_one_mul_one_sub_eq_one, scaledInverse_spec, mul_one, mul_one]

private theorem coeff_p (r : ℝ) (n : ℕ) :
    coeff n (p r) = (if n = 0 then 1 else 0) + (if n = 1 then (3/2)*r else 0) := by
  rw [p, map_add, coeff_one, coeff_C_mul, coeff_X]
  split_ifs <;> ring

theorem difference_summable {r : ℝ}
    (hl : (left : ℝ) ≤ r) (hh : r ≤ (right : ℝ)) (hz : evaluated r = 0) :
    Summable fun n => |coeff n (difference r)| := by
  have h0 : 0 ≤ r := le_trans (by exact_mod_cast endpoints.1.le) hl
  have hw : (1 : ℝ) < (weight : ℝ) := by norm_num [weight]
  obtain ⟨hs, hb⟩ := adjusted_summable_bound hl hh hz
  apply InverseThueMorse.summable_of_weighted_bound hw (B := 4)
  apply InverseThueMorse.convolution_bound (h := fun n => coeff n (adjusted r))
    (p := fun n => coeff n (p r)) (by norm_num) (by positivity)
  · intro n
    have he := congrArg (coeff n) (adjusted_mul_difference r)
    rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ',
      adjusted_zero, one_mul, Nat.sub_zero, add_comm] at he
    exact he
  · intro n
    rw [coeff_p]
    rcases n with _ | _ | n
    · norm_num
    · simp only [Nat.reduceEqDiff, if_false, if_true, zero_add, pow_one]
      rw [abs_of_nonneg (by positivity)]
      norm_num [weight, right] at hh ⊢
      linarith
    · norm_num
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

private theorem p_positive_sum {r : ℝ} (h0 : 0 ≤ r) :
    0 < ∑' n, coeff n (p r) := by
  rw [tsum_eq_sum (s := range 2)]
  · simp only [sum_range_succ, coeff_p]
    norm_num
    linarith
  · intro n hn
    have h : 2 ≤ n := Nat.le_of_not_gt (fun h => hn (mem_range.mpr h))
    simp [coeff_p, show n ≠ 0 by omega, show n ≠ 1 by omega]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem scaled_limit {r : ℝ}
    (hl : (left : ℝ) ≤ r) (hh : r ≤ (right : ℝ)) (hz : evaluated r = 0) :
    ∃ L : ℝ, 0 < L ∧ Tendsto (fun n => coeff n (scaledInverse r)) atTop (𝓝 L) := by
  have h0 : 0 ≤ r := le_trans (by exact_mod_cast endpoints.1.le) hl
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
  · exact pos_of_mul_pos_right (he ▸ p_positive_sum h0) hhpos.le
  · have hp (n : ℕ) : ∑ i ∈ range (n+1), coeff i (difference r) =
        coeff n (scaledInverse r) := by
      rw [← coeff_geom_mul, difference, mul_comm (1-X), mul_assoc, mul_comm (1-X),
        geom, mk_one_mul_one_sub_eq_one, mul_one]
    simpa only [hp, Function.comp_def] using
      (hvs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem ratio_limit :
    ∃ L : ℝ, -(24633754095588890/10^16 : ℝ) < L ∧ L < -(24633754095588889/10^16 : ℝ) ∧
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
end InverseNonprimes
