import Entropy
namespace InitialPermutable.Swap
open Filter Topology Real
noncomputable section

theorem eventual_bracket (h : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, pressure h / 2^h - δ < rate n ∧
      rate n < (pressure h + log 2) / 2^h + δ := by
  obtain ⟨K,hK⟩ := eventually_atTop.1
    (((lo_lim h).eventually_const_lt (sub_lt_self _ hd)).and
      ((hi_lim h).eventually_lt_const (lt_add_of_pos_right _ hd)))
  filter_upwards [eventually_ge_atTop ((K+2)*2^h)] with n hn
  have hp : 0 < 2^h := by positivity
  have hh := (Nat.le_div_iff_mul_le hp).mpr hn
  let k := n/2^h-1
  have he : k+1 = n/2^h := by unfold k; omega
  have hl : 2^h*(k+1) ≤ n := by rw [he,mul_comm]; exact Nat.div_mul_le_self _ _
  have hu : n ≤ 2^h*(k+2) := by
    rw [show k+2=n/2^h+1 by omega]
    exact (Nat.lt_mul_div_succ n hp).le
  have ha := bracket h k n (by omega) hl hu
  have hb := hK k (by omega)
  exact ⟨hb.1.trans_le ha.1,ha.2.trans_lt hb.2⟩

theorem rate_cauchy : CauchySeq rate := by
  apply Metric.cauchySeq_iff.mpr
  intro ε he
  have ht : Tendsto (fun h : ℕ => log 2 / 2^h) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨h,hh⟩ := (ht.eventually_lt_const (show 0 < ε/2 by positivity)).exists
  obtain ⟨N,hN⟩ := eventually_atTop.1 (eventual_bracket h (by positivity : 0 < ε/4))
  refine ⟨N,fun m hm n hn => ?_⟩
  obtain ⟨hm₁,hm₂⟩ := hN m hm
  obtain ⟨hn₁,hn₂⟩ := hN n hn
  rw [add_div] at hm₂ hn₂
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

def entropy := (cauchySeq_tendsto_of_complete rate_cauchy).choose
theorem rate_lim : Tendsto rate atTop (𝓝 entropy) :=
  (cauchySeq_tendsto_of_complete rate_cauchy).choose_spec

theorem scaled_lim (h : ℕ) :
    Tendsto (fun k : ℕ => sizeLog (2^h*k) / k) atTop (𝓝 (2^h * entropy)) := by
  have ht : Tendsto (fun k : ℕ => 2^h*k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_left _ (by positivity : 0 < 2^h)) tendsto_id
  apply ((rate_lim.comp ht).const_mul ((2:ℝ)^h)).congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp only [Function.comp_apply,rate,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  field_simp

theorem pressure_bounds (h : ℕ) :
    pressure h ≤ 2^h * entropy ∧ (2^h-1) * entropy ≤ pressure h := by
  constructor
  · have ht := shifted (f := fun k => sizeLog (2^h*k)) (scaled_lim h) 1 0
    simp only [Nat.cast_zero, add_zero] at ht
    apply le_of_tendsto_of_tendsto (mass_lim h) ht
    exact Eventually.of_forall fun k => div_le_div_of_nonneg_right (lower_log h k) (by positivity)
  · have hh : 2^h * entropy ≤ entropy + pressure h := by
      apply le_of_tendsto_of_tendsto (scaled_lim h) (rate_lim.add (mass_lim h))
      apply Eventually.of_forall
      intro k
      change sizeLog (2^h*k) / k ≤ sizeLog k / k + mass h k / k
      rw [← add_div]
      exact div_le_div_of_nonneg_right (upper_log h k) (by positivity)
    linarith

def growth := exp entropy

/-- The original odd-prefix counting function at OEIS index n is
originalCount (n-1). This includes the shift in the exponent. -/
theorem growth_limit : Tendsto
    (fun n : ℕ => (originalCount (n-1) : ℝ) ^ (1/(n:ℝ))) atTop (𝓝 growth) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have ht := shifted (f := sizeLog) rate_lim 0 1
  apply (Real.continuous_exp.continuousAt.tendsto.comp ht).congr'
  apply Eventually.of_forall
  intro k
  simp only [Function.comp_apply, Nat.add_sub_cancel, original_eq, Nat.cast_add,
    Nat.cast_one, add_zero, Real.rpow_def_of_pos (cpos k), sizeLog, mul_one_div]

theorem roots_bounds (h : ℕ) (hp : 1 ≤ h) :
    exp (pressure h) ^ (1 / (2:ℝ)^h) ≤ growth ∧
      growth ≤ exp (pressure h) ^ (1 / ((2:ℝ)^h - 1)) := by
  have hh : (1:ℝ) < 2^h := one_lt_pow₀ (by norm_num) (by omega)
  unfold growth
  rw [rpow_def_of_pos (exp_pos _),rpow_def_of_pos (exp_pos _),log_exp,
    mul_one_div,mul_one_div,exp_le_exp,exp_le_exp,div_le_iff₀ (by positivity),
    le_div_iff₀ (by linarith)]
  simpa only [mul_comm entropy] using (show pressure h ≤ entropy*2^h ∧ entropy*(2^h-1) ≤ pressure h by
    rw [mul_comm entropy,mul_comm entropy]
    exact pressure_bounds h)

#print axioms growth_limit
#print axioms roots_bounds
end
end InitialPermutable.Swap
