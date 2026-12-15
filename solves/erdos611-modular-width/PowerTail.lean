import PowerEntry

namespace CoverPowers

theorem exponent_bound {n : ℝ} (hn : 2 ≤ n) : (n-1)*exponent n ≤ 3/2 := by
  have hn' : 0 < n-1 := by linarith
  have he := Real.log_le_sub_one_of_pos (show 0 < n/(n-1) from div_pos (by linarith) hn')
  rw [← two_power hn, Real.log_rpow (by norm_num : (0:ℝ)<2),two_power hn] at he
  have hex : n/(n-1)-1=1/(n-1) := by field_simp; ring
  rw [hex, le_div_iff₀ hn'] at he
  have hv := mul_le_mul_of_nonneg_left (show (2:ℝ)/3 ≤ Real.log 2 by linarith [Real.log_two_gt_d9])
    (mul_pos hn' (exponent_pos hn)).le
  linarith only [he,hv]

theorem tail_cut {n : ℝ} (h : 10 ≤ n) : (3:ℝ)/5 ≤ (1/(2*n))^(exponent n) := by
  have hn : 2 ≤ n := by linarith
  have hp := exponent_pos hn
  have hn₀ : 0 < n := by linarith
  have h2 : 0 < 2*n := by positivity
  have hw : (1:ℝ) ≤ Real.log 20 := by
    have h₀ := Real.log_le_log (show (0:ℝ)<2*2 by norm_num) (show (2:ℝ)*2≤20 by norm_num)
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (by norm_num)] at h₀
    linarith [Real.log_two_gt_d9]
  have hg := Real.log_le_sub_one_of_pos (show 0 < 2*n/20 by positivity)
  rw [Real.log_div h2.ne' (by norm_num)] at hg
  have hu : 9*Real.log (2*n) ≤ (n-1)*Real.log 20 := by
    linarith only [hg,mul_le_mul_of_nonneg_left hw (sub_nonneg.mpr h),h]
  have he : exponent n * Real.log (2*n) ≤ 1/6 * Real.log 20 := by
    linarith only [mul_le_mul_of_nonneg_left hu hp.le,
      mul_le_mul_of_nonneg_right (exponent_bound hn) (show 0 ≤ Real.log 20 by linarith)]
  have ha : (3:ℝ)/5 ≤ (1/20:ℝ)^(1/6:ℝ) :=
    rational_power (u:=1) (v:=6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ha.trans ?_
  apply (Real.log_le_log_iff (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by positivity) _)).mp
  rw [Real.log_rpow (by norm_num),Real.log_rpow (by positivity),one_div (20:ℝ),Real.log_inv,
    one_div (2*n),Real.log_inv]
  linarith

theorem entropy_cap {z : ℝ} (hz : 0 < z) : z * (- Real.log z) ≤ 10/27 := by
  have he := Real.exp_pos 1
  have ha := Real.log_le_sub_one_of_pos (show 0 < (z * Real.exp 1)⁻¹ by positivity)
  rw [Real.log_inv,Real.log_mul hz.ne' he.ne',Real.log_exp] at ha
  have h : z * (-Real.log z) ≤ 1 / Real.exp 1 := by
    have ht : -Real.log z ≤ (z * Real.exp 1)⁻¹ := by linarith
    apply le_trans (mul_le_mul_of_nonneg_left ht hz.le)
    exact le_of_eq (by field_simp)
  refine h.trans ?_
  rw [div_le_iff₀ he]
  linarith [Real.exp_one_gt_d9]

theorem tail (n : ℝ) (hn : 10 ≤ n) : Parameters n (exponent n) (1/(2*n)) := by
  have h : 2 ≤ n := by linarith
  have hn₀ : 0 < n := by linarith
  have hn' : 0 < n-1 := by linarith
  have hp := exponent_pos h
  refine ⟨h,hp,exponent_small h,half_power h,by positivity,?_,?_,?_⟩
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith
  intro z hz _
  have hb : 19/20 ≤ 1 - 1/(2*n) := by
    have ht : 1/(2*n) ≤ 1/20 := by rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have he : (5:ℝ)/9 ≤ (1 - 1/(2*n))*(1/(2*n))^(exponent n) := by
    refine le_trans (by norm_num : (5:ℝ)/9 ≤ 19/20*(3/5)) ?_
    exact mul_le_mul hb (tail_cut hn) (by norm_num) (by linarith)
  apply le_trans _ he
  obtain heq | hz := hz.eq_or_lt
  · subst z
    norm_num
  have ht := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hz (exponent n))
  rw [Real.log_rpow hz] at ht
  linarith only [mul_le_mul_of_nonneg_left ht (mul_pos hn' hz).le,
    mul_le_mul_of_nonneg_left (entropy_cap hz) (mul_pos hn' hp).le,exponent_bound h]

end CoverPowers
#print axioms CoverPowers.tail
