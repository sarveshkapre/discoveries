import PowerShape

namespace CoverPowers

noncomputable def exponent (n : ℝ) := Real.logb 2 (n/(n-1))

theorem exponent_pos {n : ℝ} (hn : 2 ≤ n) : 0 < exponent n := by
  apply Real.logb_pos (by norm_num)
  rw [lt_div_iff₀ (by linarith : 0 < n-1)]
  linarith

theorem two_power {n : ℝ} (hn : 2 ≤ n) : (2:ℝ)^(exponent n) = n/(n-1) := by
  exact Real.rpow_logb (by norm_num) (by norm_num) (div_pos (by linarith) (by linarith))

theorem exponent_le {n q : ℝ} (hn : 2 ≤ n) (hq : n/(n-1) ≤ (2:ℝ)^q) : exponent n ≤ q := by
  by_contra! he
  have hh := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) he
  rw [two_power hn] at hh
  exact not_lt.mpr hq hh

theorem exponent_small {n : ℝ} (hn : 2 ≤ n) : exponent n ≤ 1 := by
  apply exponent_le hn
  rw [Real.rpow_one,div_le_iff₀ (by linarith : 0 < n-1)]
  linarith

theorem half_power {n : ℝ} (hn : 2 ≤ n) : n*(1/2:ℝ)^(exponent n) = n-1 := by
  rw [one_div,Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2),two_power hn,inv_div]
  field_simp

/-- A lower tangent to the power of order q+1, chosen to have
slope at least one. -/
theorem peak {q b z : ℝ} (hq : 0 < q) (hb : 0 < b) (hz : 0 ≤ z)
    (hs : 1/(1+q) ≤ (b*(1+q)/q)^q) : z*(1-z^q) ≤ b := by
  have hzq := Real.rpow_nonneg hz q
  obtain h | h := le_total z b
  · linarith [mul_nonneg hz hzq]
  let r := b*(1+q)/q
  have hr : 0 < r := by unfold r; positivity
  have hq' : 0 < 1+q := by linarith
  have he := one_add_mul_self_le_rpow_one_add (s:=z/r-1)
    (by linarith [div_nonneg hz hr.le]) (show 1 ≤ 1+q by linarith)
  rw [show 1+(z/r-1)=z/r by ring,Real.div_rpow hz hr.le,
    Real.rpow_one_add' hz hq'.ne',Real.rpow_one_add' hr.le hq'.ne'] at he
  have hr' := Real.rpow_pos_of_pos hr q
  rw [le_div_iff₀ (mul_pos hr hr')] at he
  have hid : (1 + (1+q)*(z/r-1))*(r*r^q) = ((1+q)*z-q*r)*r^q := by
    field_simp
    ring
  rw [hid] at he
  have hbr : q*r=b*(1+q) := by unfold r; field_simp
  rw [hbr] at he
  change 1/(1+q) ≤ r^q at hs
  rw [div_le_iff₀ hq'] at hs
  linarith only [he,mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr h)]

theorem rational_power {a b q : ℝ} {u v : ℕ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : 0 < v)
    (he : q*v=u) (h : b^v ≤ a^u) : b ≤ a^q := by
  apply (pow_le_pow_iff_left₀ hb (Real.rpow_nonneg ha q) hv.ne').mp
  rwa [← Real.rpow_mul_natCast ha,he,Real.rpow_natCast]

set_option maxHeartbeats 2000000 in
theorem small_entry (n a q c : ℝ) (u v : ℕ)
    (hn : 2 ≤ n) (ha : 0 < a) (hb : n*a ≤ 1) (hs : (2*n-3)*a ≤ 1)
    (hq : 0 < q) (hc : 0 < c) (hv : 0 < v) (he : q*v=u)
    (he₁ : (n/(n-1))^v ≤ (2:ℝ)^u) (he₂ : c^v ≤ a^u)
    (he₃ : (1/(1+q))^v ≤ ((1-a)*c/(n-1)*(1+q)/q)^u) :
    Parameters n (exponent n) a := by
  refine ⟨hn,exponent_pos hn,exponent_small hn,half_power hn,ha,hb,hs,?_⟩
  have hn' : 0 < n-1 := by linarith
  have h₁ : exponent n ≤ q := exponent_le hn
    (rational_power (by norm_num) (div_nonneg (by linarith) hn'.le) hv he he₁)
  have ha' : 0 < 1-a := by nlinarith
  have h₂ := (rational_power ha.le hc.le hv he he₂).trans
    (Real.rpow_le_rpow_of_exponent_ge ha (by linarith) h₁)
  have h₃ := rational_power (by positivity) (by positivity) hv he he₃
  intro z hz hz'
  obtain h | h := hz.eq_or_lt
  · subst z
    rw [zero_mul,mul_zero]
    exact mul_nonneg ha'.le (Real.rpow_nonneg ha.le _)
  have hzq := Real.rpow_le_rpow_of_exponent_ge h hz' h₁
  have h₄ := peak hq (div_pos (mul_pos ha' hc) hn') hz h₃
  have h₅ := (mul_le_mul_of_nonneg_left (sub_le_sub_left hzq 1) hz).trans h₄
  rw [le_div_iff₀ hn'] at h₅
  linarith only [h₅,mul_le_mul_of_nonneg_left h₂ ha'.le]

end CoverPowers
#print axioms CoverPowers.half_power
#print axioms CoverPowers.peak
#print axioms CoverPowers.small_entry
