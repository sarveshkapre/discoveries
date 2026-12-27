import Ranked.Missing

/-!
# Choosing the number of blocks

Spend a factor q of tree size per block. Choose q between the mass
cost exp d and the value m^(1/target). Then both the expected number
of visits to each retained endpoint and the surplus of endpoints over
the target grow exponentially in the number of blocks.
-/

noncomputable section
open Real Filter
namespace Ranked

theorem cost_interval {d : ℕ} {m : ℝ} (hm : exp (target*d) < m) :
    ∃ q : ℝ, 1 < q ∧ 1 < q * exp (-(d:ℝ)) ∧ q^target < m := by
  have h := (exp_pos _).trans hm
  have e : (d:ℝ) < log m / target := by
    rw [lt_div_iff₀ target_pos, mul_comm, lt_log_iff_exp_lt h]
    exact hm
  obtain ⟨x, hd, hx⟩ := exists_between e
  have p : 0 < x := lt_of_le_of_lt (by positivity) hd
  refine ⟨exp x, one_lt_exp_iff.mpr p, ?_, ?_⟩
  · rw [← exp_add, one_lt_exp_iff]
    linarith
  · rw [← exp_mul, ← lt_log_iff_exp_lt h]
    exact (lt_div_iff₀ target_pos).mp hx

theorem enough_size {q m : ℝ} {L : ℕ} (hL : 0 < L) (hq : 1 < q) (hm : q^target < m) :
    ∀ᶠ l : ℕ in atTop, (q^(l+1))^target ≤ L * m^l / 2 := by
  have p : 0 < q := zero_lt_one.trans hq
  have t := rpow_pos_of_pos p target
  have ratio : 1 < m/q^target := (one_lt_div t).mpr hm
  have h := (tendsto_pow_atTop_atTop_of_one_lt ratio).eventually_gt_atTop
    (2*q^target / (L:ℝ))
  filter_upwards [h] with l e
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at e
  rw [← rpow_natCast_mul p.le, mul_comm _ target, rpow_mul_natCast p.le, pow_succ]
  linarith only [e]

/-- Exponentially many candidates cost less than an exponential
penalty for missing a large expected number of visits. -/
theorem crush {c y b ε : ℝ} (hc : 0 < c) (hy : 1 < y) (hb : 0 < b) (hε : 0 < ε) (L : ℕ) :
    ∀ᶠ l : ℕ in atTop, 4*L * (b^l * exp (-(c/2)*y^l)) < ε := by
  have pos := zero_lt_one.trans hy
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 1 hy).eventually
    (gt_mem_nhds (show 0 < c/2 / (b+1) by positivity))
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (exp_pos (-1)).le (exp_lt_one_iff.mpr (by norm_num))).const_mul (4*(L:ℝ))
  rw [mul_zero] at t
  filter_upwards [h, t.eventually (gt_mem_nhds hε)] with l e f
  rw [pow_one, div_lt_div_iff₀ (by positivity) (by positivity)] at e
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) f
  have u : b ≤ exp b := by linarith only [add_one_le_exp b]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb.le u l) (exp_pos _).le).trans ?_
  rw [← exp_nat_mul, ← exp_add, ← exp_nat_mul, exp_le_exp]
  linarith only [e]

theorem small_fee {q c ε : ℝ} {d : ℕ} (hc : 0 < c) (hε : 0 < ε)
    (hy : 1 < q * exp (-(d:ℝ))) (r L : ℕ) :
    ∀ᶠ l : ℕ in atTop, ∀ n : ℕ, q^l ≤ n → fee r L l n (c * exp (-(d:ℝ))^l) < ε := by
  have b := mul_pos (width_pos r) (show 0 < (2:ℝ)^r by positivity)
  filter_upwards [crush hc hy b hε L] with l e
  intro n h
  have p : exp (-(c * exp (-(d:ℝ))^l)/2)^n ≤ exp (-(c/2)*(q*exp (-(d:ℝ)))^l) := by
    rw [← exp_nat_mul, exp_le_exp, mul_pow]
    linarith only [mul_le_mul_of_nonneg_right h
      (show 0 ≤ c*exp (-(d:ℝ))^l by positivity)]
  rw [fee, pow_add, pow_mul]
  rw [mul_pow (width r)] at e
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left p
    (by positivity)) (by have a := width_pos r; positivity)) ?_
  refine lt_of_eq_of_lt ?_ e
  ring

theorem schedule {c ε m : ℝ} {r d L : ℕ} (hc : 0 < c) (hε : 0 < ε)
    (hm : exp (target*d) < m) (hL : 0 < L) :
    ∀ᶠ n : ℕ in atTop, ∃ l : ℕ, (n:ℝ)^target ≤ L * m^l / 2 ∧
      fee r L l n (c * exp (-(d:ℝ))^l) < ε := by
  obtain ⟨q, hq, h, e⟩ := cost_interval hm
  obtain ⟨b, step⟩ := eventually_atTop.mp
    ((enough_size hL hq e).and (small_fee hc hε h r L))
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (q^b)] with n hn hn'
  obtain ⟨l, x, y⟩ := exists_nat_pow_near (show 1 ≤ (n:ℝ) by exact_mod_cast hn) hq
  have bl : b ≤ l := by
    by_contra! g
    have p := pow_le_pow_right₀ hq.le (show l+1 ≤ b by omega)
    exact (not_lt.mpr p) (hn'.trans y)
  exact ⟨l, (rpow_le_rpow (by positivity) y.le target_pos.le).trans (step l bl).1,
    (step l bl).2 n x⟩

end Ranked
