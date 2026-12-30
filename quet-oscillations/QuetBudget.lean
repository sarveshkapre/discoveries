module

public import QuetCutoff
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-!
# A finite power sum and an explicit truncation boundary

The least j with n ≤ 2^(j^2 2^j) works for all n. At the boundary
n = 2^(r(r+3)2^r), it asks for r+1 terms, and using only r terms
misses the answer by an asymptotic nonzero constant times n.
-/

namespace Quet.Cut
open Filter Topology Real Asymptotics

def ceiling (j : ℕ) : ℕ := 2^(j^2 * 2^j)
def edge (j : ℕ) : ℕ := 2^(j*(j+3) * 2^j)

lemma ceiling_mono : Monotone ceiling := by
  intro a b hab
  unfold ceiling
  gcongr

lemma self_le (j : ℕ) : j ≤ ceiling j := by
  have h : j ≤ j^2 * 2^j :=
    (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  exact h.trans (Nat.lt_two_pow_self).le

lemma ceiling_exists (n : ℕ) : ∃ j, n ≤ ceiling j := ⟨n,self_le n⟩

def budget (n : ℕ) := Nat.find (ceiling_exists n)

lemma budget_spec (n : ℕ) : n ≤ ceiling (budget n) := Nat.find_spec (ceiling_exists n)

lemma budget_le_iff {n j : ℕ} : budget n ≤ j ↔ n ≤ ceiling j :=
  ⟨fun h => (budget_spec n).trans (ceiling_mono h), Nat.find_min' (ceiling_exists n)⟩

lemma budget_tends : Tendsto budget atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_gt_atTop (ceiling b)] with n hn
  exact le_of_lt (lt_of_not_ge fun h => hn.not_ge (budget_le_iff.mp h))

theorem edge_budget {j : ℕ} (hj : 1 ≤ j) : budget (edge j) = j+1 := by
  have h1 : ceiling j < edge j := by
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    exact Nat.mul_lt_mul_of_pos_right (by nlinarith) (by positivity)
  have h2 : edge j ≤ ceiling (j+1) := by
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    rw [pow_succ 2 j,← mul_assoc,mul_comm ((j+1)^2) (2^j),mul_assoc (2^j),
      mul_comm (j*(j+3))]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  exact le_antisymm (budget_le_iff.mpr h2)
    (Nat.succ_le_of_lt (lt_of_not_ge fun h => h1.not_ge (budget_le_iff.mp h)))

lemma edge_tends : Tendsto edge atTop atTop := by
  apply tendsto_atTop_mono (f := fun j : ℕ => j) _ tendsto_id
  intro j
  refine (self_le j).trans ?_
  unfold edge ceiling
  gcongr; nlinarith

noncomputable section

lemma log_power (i : ℕ) : log (((2^i:ℕ):ℝ)) = (i:ℝ)*log 2 := by
  rw [Nat.cast_pow, Nat.cast_ofNat,Real.log_pow]

theorem edge_X (r : ℕ) : X (edge r) r = 0 := by
  rw [X,edge,log_power,bias,one_div,inv_pow,pow_succ _ r]
  push_cast
  field_simp
  ring

theorem edge_limit {b : ℕ → ℕ} (hb : FollowsRule b) :
    Tendsto (fun r => after b (edge r) r) atTop (𝓝 amplitude) := by
  have ht := transition hb edge_tends (R:=fun j => j) tendsto_id
    (v:=0) (by simpa only [edge_X] using
      (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ))))
  simpa only [id_eq,Real.exp_zero,mul_one] using ht

lemma budget_X (n : ℕ) (hn : 1 ≤ n) :
    X n (budget n) ≤ -3/2 * budget n * log 2 := by
  let j := budget n
  have h := Real.log_le_log (show 0 < (n:ℝ) by exact_mod_cast hn)
    (show (n:ℝ) ≤ (ceiling j:ℕ) by exact_mod_cast budget_spec n)
  rw [ceiling,log_power] at h
  push_cast at h
  unfold X bias
  rw [one_div,inv_pow,pow_succ,← div_eq_mul_inv,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  change log (n:ℝ) ≤ (-3/2*(j:ℝ)*log 2 + (j:ℝ)*(j+3)/2*log 2)*(2^j*2)
  linarith only [h]

lemma budget_low : Tendsto (fun n => X n (budget n)) atTop atBot := by
  have ht : Tendsto (fun n => (budget n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp budget_tends
  have hc : -3 / 2 * log (2:ℝ) < 0 :=
    mul_neg_of_neg_of_pos (by norm_num) (Real.log_pos (by norm_num))
  apply tendsto_atBot.2
  intro u
  filter_upwards [eventually_ge_atTop 1,(ht.const_mul_atTop_of_neg hc).eventually
    (eventually_le_atBot u)] with n hn h
  refine (budget_X n hn).trans ?_
  linarith only [h]

theorem budget_limit {b : ℕ → ℕ} (hb : FollowsRule b) :
    Tendsto (fun n => after b n (budget n)) atTop (𝓝 0) :=
  (criterion hb (N:=fun n => n) tendsto_id budget_tends).mpr budget_low

/-- The index i is cut off by an integer test. An arbitrary jump depth
may be chosen separately for each call. -/
def entries (n : ℕ) (k : ℕ → ℕ) (i : ℕ) : ℕ :=
  if 0 < i ∧ i^2 ≤ 16*n then Fast.value i (k i) else 0

lemma entries_prefix {b : ℕ → ℕ} (hb : FollowsRule b) (n : ℕ) (k : ℕ → ℕ) :
    PrefixOf n (entries n k) b := by
  intro i hi hh
  have he : (i:ℝ)^2 ≤ (4*√n)^2 := by gcongr
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),show (4:ℝ)^2=16 by norm_num] at he
  rw [entries,ite_eq_left ⟨hi, by exact_mod_cast he⟩]
  exact Fast.value_of_rule hb _ hi

/-- A finite sum and a correction based only on n and a choice of jump depths.
The real-valued integrals in tableCorrection are mathematical definitions. -/
def estimate (n : ℕ) (k : ℕ → ℕ) :=
  (n:ℝ)^2/2 - approx (budget n) n - n * tableCorrection n (entries n k)

theorem finite_expansion {b : ℕ → ℕ} (hb : FollowsRule b) (K : ℕ → ℕ → ℕ) :
    Tendsto (fun n => (estimate n (K n) - b n)/n) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply (tendsto_zero_iff_norm_tendsto_zero.mp (budget_limit hb)).congr'
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [after,estimate,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    table_correct hb hn (entries_prefix hb _ _)]
  congr 2
  ring

lemma D_le (j : ℕ) : D j ≤ 1/2 := by
  induction j with
  | zero =>
    simp only [D,bias,coeff,Nat.cast_zero,zero_mul,zero_div,Real.exp_zero,pow_zero,
      one_mul,mul_one]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  | succ j ih =>
    have hp := q_pos j
    have hq : q j ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have h := rpow_one_add_le_one_add_mul_self (by norm_num : (-1:ℝ) ≤ 1) hp.le hq
    rw [one_add_one_eq_two,mul_one,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2)] at h
    rw [D_succ,change,Real.exp_sub,Real.exp_log (by positivity)]
    exact (mul_le_of_le_one_right (D_pos j).le
      ((div_le_one (by positivity)).mpr h)).trans ih

/-- The price of using the integer cutoff in place of the convergent series. -/
theorem budget_error {n : ℕ} (hn : 1 ≤ n) :
    |seriesPart n - approx (budget n) n| ≤ (n:ℝ)*exp (-3/2 * budget n * log 2) := by
  refine (tail_bound hn _).trans ?_
  rw [term_size hn,← mul_assoc]
  have h : 2*D (budget n) ≤ 1 := by linarith only [D_le (budget n)]
  exact (mul_le_of_le_one_left (by positivity) h).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (budget_X n hn)) (by positivity))

lemma log_upper {n : ℕ} (hn : 1 ≤ n) :
    log (n:ℝ) ≤ (budget n:ℝ)^2 * (2:ℝ)^budget n := by
  have h := Real.log_le_log (show 0 < (n:ℝ) by exact_mod_cast hn)
    (show (n:ℝ) ≤ (ceiling (budget n):ℕ) by exact_mod_cast budget_spec n)
  rw [ceiling,log_power] at h
  push_cast at h
  exact h.trans (mul_le_of_le_one_right (by positivity)
    (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]))

lemma budget_speed {n : ℕ} (hn : 1 < n) (hl : 1 ≤ log (log (n:ℝ))) :
    exp (-3/2 * budget n * log 2) ≤ speed n := by
  let j := budget n
  have hj : (j:ℝ) ≤ (2:ℝ)^j := by exact_mod_cast (Nat.lt_two_pow_self (n:=j)).le
  have hp : 0 < log (n:ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hL : log (n:ℝ) ≤ ((2:ℝ)^j)^8 := by
    refine (log_upper (show 1 ≤ n by omega)).trans ?_
    calc
      _ ≤ ((2:ℝ)^j)^2 * (2:ℝ)^j := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Nat.cast_nonneg _) hj 2) (by positivity)
      _ = ((2:ℝ)^j)^3 := (pow_succ _ 2).symm
      _ ≤ _ := pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (by decide)
  have h : (1/(2:ℝ)^j)^8 ≤ log (log (n:ℝ))/log n := by
    rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) hp,one_mul]
    exact hL.trans (le_mul_of_one_le_left (by positivity) hl)
  have he := Real.rpow_le_rpow (by positivity) h (by norm_num : (0:ℝ) ≤ 1/8)
  rw [← Real.rpow_natCast_mul (by positivity),show ((8:ℕ):ℝ)*(1/8:ℝ)=1 by norm_num,
    Real.rpow_one] at he
  refine le_trans ?_ he
  rw [← Real.le_log_iff_exp_le (by positivity),Real.log_div (by norm_num)
    (by positivity),Real.log_pow,Real.log_one]
  linarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) j)
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

/-- The same rate holds for the finite formula. It is uniform over all
choices of the depths used for evaluating the table entries. -/
theorem finite_rate {b : ℕ → ℕ} (hb : FollowsRule b) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ → ℕ,
      |estimate n k - b n| ≤ C * ((n:ℝ)*speed n) := by
  obtain ⟨K,hK⟩ := prefix_expansion hb
  refine ⟨1+K,?_⟩
  have hl := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [hK,eventually_gt_atTop 1,hl.eventually (eventually_ge_atTop 1)] with n h hn hg
  intro k
  let v := entries n k
  have he := (budget_error (show 1 ≤ n by omega)).trans
    (mul_le_mul_of_nonneg_left (budget_speed hn hg) (Nat.cast_nonneg _))
  have hv := h v (entries_prefix hb n k)
  rw [show estimate n k - b n = seriesPart n - approx (budget n) n +
    ((n:ℝ)^2/2-b n-seriesPart n-n*tableCorrection n v) by unfold estimate v; ring]
  exact (abs_add_le _ _).trans (by linarith only [hv,he])

lemma log_lower {n : ℕ} (hj : 2 ≤ budget n) :
    (budget n:ℝ)^2 * (2:ℝ)^budget n ≤ 2^4 * log n := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show budget n ≠ 0 by omega)
  have h : ceiling k < n := lt_of_not_ge fun h => by have := budget_le_iff.mpr h; omega
  have hg := Real.log_le_log (show 0 < (ceiling k:ℝ) by unfold ceiling; positivity)
    (show (ceiling k:ℝ) ≤ n by exact_mod_cast h.le)
  rw [ceiling,log_power] at hg
  push_cast at hg
  rw [hk,pow_succ (2:ℝ) k,Nat.cast_succ]
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have hi : ((k:ℝ)+1)^2 ≤ 4*(k:ℝ)^2 := by nlinarith
  linarith only [hg,mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ (2:ℝ)^k),
    mul_le_mul_of_nonneg_left Means.half_log_two
      (by positivity : 0 ≤ (k:ℝ)^2 * (2:ℝ)^k)]

/-- The truncation depth loses two iterated logarithms in the numerator,
whereas the extreme-value law loses just one. -/
theorem budget_size {n : ℕ} (hn : 1 < n) (hj : 8 ≤ budget n) :
    |(log (log (n:ℝ)) - 2*log (log (log (n:ℝ)))) / log 2 - budget n| ≤ 8 := by
  let j := budget n
  have hj8 : (8:ℝ) ≤ j := by exact_mod_cast hj
  have hjp : (0:ℝ) < j := by linarith
  have hp : 0 < log (n:ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hlo := Real.log_le_log (by positivity) (log_lower (n:=n) (by omega))
  have hhi := Real.log_le_log hp (log_upper (n:=n) (by omega))
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity)
    hp.ne',Real.log_pow,Real.log_pow,Real.log_pow] at hlo
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hhi
  push_cast at hlo hhi
  have h2 := Means.half_log_two
  have hu : log (2:ℝ) ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have h1 : (j:ℝ)/2^2 ≤ log (log (n:ℝ)) := by
    linarith only [hlo,Real.log_nonneg (show (1:ℝ) ≤ j by linarith),hj8,
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ (j:ℝ)-4 by linarith)]
  have h3 : log (log (n:ℝ)) ≤ 2^2 * (j:ℝ) := by
    linarith only [hhi,Real.log_le_sub_one_of_pos hjp,hjp,
      mul_le_mul_of_nonneg_left hu hjp.le]
  have h4 := Real.log_le_log (by positivity) h1
  have h5 := Real.log_le_log (by linarith only [h1,hjp]) h3
  rw [Real.log_div hjp.ne' (by positivity),Real.log_pow] at h4
  rw [Real.log_mul (by positivity) hjp.ne',Real.log_pow] at h5
  push_cast at h4 h5
  have h0 : 0 < log (2:ℝ) := by linarith
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ h0]
    linarith only [hlo,h5]
  · rw [sub_le_iff_le_add,div_le_iff₀ h0]
    linarith only [hhi,h4,h0]

end
end Quet.Cut
