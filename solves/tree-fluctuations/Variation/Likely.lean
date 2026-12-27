import Variation.Rounds

/-!
# The lower exponent with high probability

Between the powers (B^(m+1))^k and (B^(m+1))^(k+1), start at
s = (B^m)^k vertices and amplify k times. For large m and k the
cost of reserving these rounds fits between two prescribed exponents.
-/

noncomputable section
namespace Variation
open Real Filter
open scoped Topology

private theorem thresholds {b a : ℝ} (hb : 0 ≤ b) {m B k n : ℕ}
    (hm : 2*b < m*(a-b)) (hB : 1 < B) (hk : m+1 ≤ k)
    (hn : n < (B^(m+1))^(k+1)) :
    (n:ℝ)^b ≤ (((B^m)^k:ℕ):ℝ)^a := by
  have p : 1 < (B:ℝ) := by exact_mod_cast hB
  refine (rpow_le_rpow (by positivity) (Nat.cast_le.mpr hn.le) hb).trans ?_
  rw [← pow_mul,← pow_mul,Nat.cast_pow,Nat.cast_pow,← rpow_natCast_mul (by positivity),
    ← rpow_natCast_mul (by positivity)]
  apply rpow_le_rpow_of_exponent_le p.le
  push_cast
  have w : (m:ℝ)+1 ≤ k := by exact_mod_cast hk
  linarith only [mul_le_mul_of_nonneg_right hm.le (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_right w hb]

private theorem cancel {D : ℝ} (h : 1 < D) {A : ℕ} (p : 1 < A) (k : ℕ) :
    D^k * (((A^k:ℕ):ℝ)^(-(log D/log A))) = 1 := by
  have w : 1 < (A:ℝ) := by exact_mod_cast p
  have t : 0 < (A:ℝ) := zero_lt_one.trans w
  have z := zero_lt_one.trans h
  rw [Nat.cast_pow,rpow_neg (by positivity),← rpow_natCast_mul t.le,
    mul_comm (k:ℝ),rpow_mul_natCast t.le,rpow_def_of_pos t,
    mul_div_cancel₀ _ (log_pos w).ne',exp_log z,mul_inv_cancel₀ (by positivity)]

private theorem many_rounds {b a ε : ℝ} (hb : 0 ≤ b) (h : b < a) (ha : a < γ)
    (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1-ε < success ((n:ℝ)^b) n n := by
  obtain ⟨B,hB,g⟩ := reward_gt he
  obtain ⟨m,hm⟩ := exists_nat_gt (2*b/(a-b))
  rw [div_lt_iff₀ (sub_pos.mpr h)] at hm
  have p : 1 < B := hB
  have hm' : m ≠ 0 := by
    rintro rfl
    simp at hm
    linarith
  let A := B^m
  let M := B^(m+1)
  have big : 1 < A := one_lt_pow₀ p hm'
  have wide : 1 < M := one_lt_pow₀ p (by omega)
  have qa : 1 < (A:ℝ) := by exact_mod_cast big
  let d := log (reward B ε)/log A
  have hd : 0 < d := div_pos (log_pos g) (log_pos qa)
  have v := (tendsto_pow_atTop_atTop_of_one_lt big).eventually (start_chance ha hd)
  obtain ⟨K,w⟩ := eventually_atTop.mp v
  filter_upwards [eventually_ge_atTop (M^(K+m+1)),eventually_ge_atTop 1] with n hn pos
  obtain ⟨k,u,f⟩ := exists_nat_pow_near pos wide
  have kl := (Nat.pow_lt_pow_iff_right wide).mp (lt_of_le_of_lt hn f)
  let s := A^k
  have hs : 0 < s := pow_pos (zero_lt_one.trans big) _
  have z : B^k*s ≤ n := by
    simpa only [M,pow_succ' B m,mul_pow,s,A] using u
  have price := thresholds hb hm p (by omega : m+1 ≤ k) f
  have start : (s:ℝ)^(-d) ≤ success ((n:ℝ)^b) s s := by
    have t := w k (by omega)
    rw [← success_same] at t
    exact t.trans
      (success_threshold s price)
  by_contra! y
  have bp := Nat.mul_pos (pow_pos (zero_lt_one.trans p) k) hs
  have bnd := (success_mono bp z z ((n:ℝ)^b)).trans y
  have low := (mul_le_mul_of_nonneg_left start (pow_nonneg (zero_lt_one.trans g).le k)).trans
    ((repeat_success hB hs g k bnd).trans bnd)
  have eq : reward B ε ^ k * (s:ℝ)^(-d) = 1 := cancel g big k
  linarith only [low,eq,he]

/-- Every exponent strictly below γ is attained with probability tending to one. -/
theorem lower_likely {b : ℝ} (h : b < γ) :
    Tendsto (fun n : ℕ => chance n (fun t u => (n:ℝ)^b < R t u)) atTop (𝓝 1) := by
  simp_rw [← success_same]
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨a,p,q⟩ := exists_between (max_lt h γ_pos)
    filter_upwards [many_rounds (le_max_right b 0) p q (sub_pos.mpr hx),
      eventually_ge_atTop 1] with n u hn
    rw [sub_sub_cancel] at u
    exact u.trans_le (success_threshold n
      (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ)) (le_max_left _ _)))
  intro x hx
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (success_le _ hn hn).trans_lt hx

end Variation
