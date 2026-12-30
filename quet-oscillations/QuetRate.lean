module

public import QuetResult

@[expose] public section

/-!
# An explicit error at the linear scale

All noise terms except the last are evaluated at least at the square
of the last argument. This removes the factor counting the scales.
-/

namespace Quet
open Real Finset Means Filter Topology Asymptotics
noncomputable section

lemma noise_before {C x : ℝ} (hc : Envelope C) (hx : 1 ≤ x)
    {i : ℕ} (hi : i < depth x) :
    |(-1:ℝ)^i * cascade 2 i noise (zoom x i)| ≤
      1024*allowance C * (decay x)^2 := by
  have ht : 0 < zoom x (depth x) := by linarith [zoom_ge hx (depth x)]
  have hv : 0 ≤ zoom x i := by linarith [zoom_ge hx i]
  have hz : (zoom x (depth x))^2 ≤ zoom x i := by
    have h : zoom x (depth x) ≤ √(zoom x i) := zoom_anti hx (show i+1 ≤ depth x from hi)
    exact (pow_le_pow_left₀ ht.le h 2).trans_eq (Real.sq_sqrt hv)
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,decay,div_pow,one_pow,
    show ((zoom x (depth x))^(1/8:ℝ))^2 = ((zoom x (depth x))^2)^(1/8:ℝ) by
      rw [← Real.rpow_mul_natCast ht.le,← Real.rpow_natCast_mul ht.le,mul_comm],← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (sq_nonneg _) hz (by norm_num))
    (abs_nonneg _)).trans (noise_through i hc _ (zoom_ge hx i))

lemma clean_error {C x : ℝ} (hc : Envelope C) (hx : 1 ≤ x) (hm : 2 ≤ depth x)
    (hs : (depth x:ℝ)*decay x ≤ 1) :
    |profile x - oscillation x| ≤ (fineConstant C + 1024*allowance C + 22000)*decay x := by
  have hp := hc.allowance_pos
  have h0 := decay_pos hx
  have hy : 0 < zoom x (depth x) := by linarith [zoom_ge hx (depth x)]
  have hlast : |(-1:ℝ)^depth x * cascade 2 (depth x) noise (zoom x (depth x))| ≤
      1024*allowance C * decay x := by
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,decay,
      ← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    exact noise_through _ hc _ (zoom_ge hx _)
  have hearly : ∑ i ∈ range (depth x),
      |(-1:ℝ)^i * cascade 2 i noise (zoom x i)| ≤ 1024*allowance C * decay x := by
    refine (sum_le_sum (fun i h => noise_before hc hx (mem_range.mp h))).trans ?_
    rw [sum_const,card_range,nsmul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left hs
      (show 0 ≤ 1024*allowance C*decay x by positivity)]
  refine (abs_sub_le (profile x) (mixedSum x (depth x+1)) (oscillation x)).trans ?_
  rw [alternating]
  refine (add_le_add ((abs_add_le _ _).trans
    (add_le_add (abs_sum_le_sum_abs _ _) le_rfl)) (transition_error hx hm)).trans ?_
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,sum_range_succ]
  unfold fineConstant
  linarith only [hlast,hearly,fine_tail hx]

def speed (n : ℕ) := (log (log (n:ℝ))/log n)^(1/8:ℝ)

/-- Invert the stopping threshold without a continuous inverse. -/
lemma depth_ratio {n : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ depth (start n)) :
    1/(2:ℝ)^depth (start n) ≤ 16*(log (log (n:ℝ))/log n) := by
  let x := start n
  have hx : 1 ≤ x := start_ge hn
  have hx' : 0 < x := by linarith
  have h0 : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  have h1 : x ≤ n := by linarith [clock_lo x,show clock x = n from clock_start n]
  have h2 : (n:ℝ) ≤ 3*x := by simpa [x,clock_start] using clock_hi hx
  have hd : (depth x:ℝ) ≤ 4*log (log n) := by
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show depth x ≠ 0 by
      change 2 ≤ depth x at hm
      omega)
    have hk1 : 1 ≤ (k:ℝ) := by
      change 2 ≤ depth x at hm
      exact_mod_cast (show 1 ≤ k by omega)
    have hl : threshold k < log x := lt_of_not_ge fun h => by
      have := depth_le h
      omega
    have ht : (2:ℝ)^k ≤ log n := by
      refine le_trans (le_mul_of_one_le_right (by positivity) hk1) ?_
      exact (threshold_lower k).trans (hl.le.trans (Real.log_le_log hx' h1))
    have he := Real.log_le_log (by positivity) ht
    rw [Real.log_pow] at he
    rw [hk,Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left Means.half_log_two (Nat.cast_nonneg (α := ℝ) k)]
  have hu : log (n:ℝ) ≤ 4*depth x * (2:ℝ)^depth x := by
    have ha := Real.log_le_log (by linarith : 0 < (n:ℝ)) h2
    rw [Real.log_mul (by norm_num) hx'.ne'] at ha
    have hb := depth_spec x
    unfold threshold at hb
    have hc : 1 ≤ (depth x:ℝ) * (2:ℝ)^depth x := one_le_mul_of_one_le_of_one_le
      (by change 2 ≤ depth x at hm; exact_mod_cast (show 1 ≤ depth x by omega))
      (one_le_pow₀ (by norm_num))
    have he : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith only [ha,hb,hc,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),
      mul_le_mul_of_nonneg_left he (show 0 ≤ (depth x:ℝ)*(2:ℝ)^depth x by positivity)]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (Real.log_pos h0)]
  change 1 * log (n:ℝ) ≤ 16 * log (log n) * (2:ℝ)^depth x
  linarith only [hu,mul_le_mul_of_nonneg_right hd (show 0 ≤ (2:ℝ)^depth x by positivity)]

lemma decay_rate {n : ℕ} (hn : 3 ≤ n) (hm : 2 ≤ depth (start n)) :
    decay (start n) ≤ 32*speed n := by
  have hr := depth_ratio hn hm
  have hu : 0 ≤ log (log (n:ℝ))/log n := by
    have h := (show 0 ≤ 1/(2:ℝ)^depth (start n) by positivity).trans hr
    linarith
  have hh := Real.rpow_le_rpow (by positivity) hr (by norm_num : (0:ℝ) ≤ 1/8)
  rw [Real.div_rpow (by norm_num) (by positivity),Real.one_rpow,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm (depth (start n):ℝ),
    Real.rpow_mul_natCast (by norm_num),Real.mul_rpow (by norm_num) hu] at hh
  have h16 : (16:ℝ)^(1/8:ℝ) ≤ 16 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 16)
      (show (1/8:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  refine (decay_le (start_ge hn)).trans ?_
  unfold speed
  rw [div_eq_mul_one_div]
  linarith only [hh,mul_le_mul_of_nonneg_right h16
    (show 0 ≤ (log (log (n:ℝ))/log n)^(1/8:ℝ) by positivity)]

/-- The oscillatory expansion has a quantitative sublinear error. -/
theorem rate_of_rule {b : ℕ → ℕ} (hb : FollowsRule b) :
    (fun n : ℕ => (n:ℝ)^2/2 - b n - seriesPart n - n*oscillation (start n))
      =O[atTop] (fun n : ℕ => (n:ℝ)*speed n) := by
  obtain ⟨C,hc⟩ := envelope_exists
  let K := fineConstant C + 1024*allowance C + 22000
  have hp := hc.allowance_pos
  have hK : 0 ≤ K := by unfold K fineConstant; positivity
  apply IsBigO.of_bound (32*K)
  filter_upwards [eventually_ge_atTop 3,depth_tends.eventually (eventually_ge_atTop 2),
    accumulated_decay.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with n hn hm he
  have hx := start_ge hn
  have hs : (depth (start n):ℝ) * decay (start n) ≤ 1 := by
    change ((depth (start n):ℝ)+1)*decay (start n) < 1 at he
    linarith only [he,decay_pos hx]
  have hh := (clean_error hc hx hm hs).trans (mul_le_mul_of_nonneg_left (decay_rate hn hm) hK)
  rw [profile_start] at hh
  have hid : (n:ℝ)^2/2 - b n - seriesPart n - n*oscillation (start n) =
      (e n - oscillation (start n))*n := by
    rw [hb.unique (show 1 ≤ n by omega),sub_mul,e_mul,remainder,gap,mul_comm (oscillation _)]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,hid,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  refine (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans ?_
  calc
    _ = 32*K*((n:ℝ)*speed n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)

end
end Quet
