module

public import QuetTable
public import QuetAccess

@[expose] public section

/-!
# The moving boundary between the powers and the oscillation

For a truncation of length r, the first omitted power divided by n
has size D(r) exp(X(n,r)). The amplitude D(r) tends to a strictly
positive constant. The estimate on the rest is uniform in n.
-/

namespace Quet.Cut
open Finset Real Filter Topology
noncomputable section

def q (k : ℕ) : ℝ := (1/2:ℝ)^(k+2)
def bias (k : ℕ) : ℝ := (k:ℝ) * (k+3) / 2 * log 2
def X (n k : ℕ) := log (n:ℝ) * (1/2:ℝ)^(k+1) - bias k
def D (k : ℕ) := (-1:ℝ)^k * coeff k * exp (bias k)
def change (k : ℕ) := log 2 * q k - log (1 + q k)
def amplitude := coeff 0 * exp (∑' k, change k)

lemma q_pos (k : ℕ) : 0 < q k := by unfold q; positivity

lemma q_exp (k : ℕ) : exp (((k:ℝ)+2) * log 2) * q k = 1 := by
  have hh : ((k:ℝ)+2) * log 2 = log ((2:ℝ)^(k+2)) := by
    rw [Real.log_pow]
    push_cast
    ring
  rw [hh,Real.exp_log (by positivity),q,one_div,inv_pow]
  exact mul_inv_cancel₀ (by positivity)

lemma ratio (k : ℕ) :
    coeff (k+1) = -(coeff k * q k * exp (log 2 * q k) / (1 + q k)) := by
  have he : exponent k = 1 + 2 * q k := by
    unfold exponent q
    rw [pow_succ _ (k+1)]
    ring
  have hs : exponent (k+1) = 1 + q k := rfl
  have hp : 0 < q k := q_pos k
  rw [coeff,he,hs,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),
    mul_add,mul_one,Real.exp_add,Real.exp_log (by norm_num),response]
  field_simp
  ring

lemma D_pos (k : ℕ) : 0 < D k := mul_pos (coeff_sign _) (by positivity)

lemma D_succ (k : ℕ) : D (k+1) = D k * exp (change k) := by
  have hb : bias (k+1) = bias k + ((k:ℝ)+2) * log 2 := by
    unfold bias
    push_cast
    ring
  have hp := q_pos k
  rw [D,D,ratio,hb,Real.exp_add,change,Real.exp_sub,Real.exp_log (by positivity),
    pow_succ]
  linear_combination ((-1:ℝ)^k * coeff k * exp (log 2 * q k) * exp (bias k) /
    (1+q k)) * q_exp k

lemma D_eq (r : ℕ) : D r = coeff 0 * exp (∑ k ∈ range r, change k) := by
  induction r with
  | zero => simp [D,bias]
  | succ r ih => rw [D_succ,ih,sum_range_succ,Real.exp_add,mul_assoc]

lemma change_summable : Summable change := by
  have hq : Summable q := by
    have h := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (1/2:ℝ) < 1)
    unfold q
    simpa only [pow_add] using h.mul_right ((1/2:ℝ)^2)
  refine Summable.of_norm_bounded hq (fun k => ?_)
  have hp := q_pos k
  have hl : log (1+q k) ≤ q k := by
    linarith only [Real.log_le_sub_one_of_pos (show 0 < 1+q k by positivity)]
  have h2 : log (2:ℝ) ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rw [Real.norm_eq_abs,change,abs_le]
  constructor
  · linarith only [mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ)≤2)) hp.le,hl]
  · linarith only [mul_le_mul_of_nonneg_right h2 hp.le,
      Real.log_nonneg (show 1 ≤ 1+q k by linarith)]

theorem amplitude_pos : 0 < amplitude := by
  unfold amplitude
  rw [coeff]
  positivity

theorem D_limit : Tendsto D atTop (𝓝 amplitude) := by
  simp_rw [funext D_eq]
  exact tendsto_const_nhds.mul (Real.continuous_exp.continuousAt.tendsto.comp
    change_summable.hasSum.tendsto_sum_nat)

lemma power_decrease {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (n:ℝ)^exponent (k+1) ≤ (n:ℝ)^exponent k :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (exponent_drop k).le

lemma term_half {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    |term (k+1) n| ≤ |term k n|/2 := by
  simp only [term,abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have h := mul_le_mul (coeff_decay k) (power_decrease hn k) (by positivity) (by positivity)
  linarith only [h]

lemma term_shrink {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    |term (k+1) n| ≤ 2*q k * |term k n| := by
  have hq : q k ≤ 1 := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hp := q_pos k
  have ht : exp (log 2 * q k) ≤ 2 := by
    rw [← Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)]
    exact mul_le_of_le_one_right (Real.log_nonneg (by norm_num)) hq
  have hc : |coeff (k+1)| ≤ 2*q k*|coeff k| := by
    rw [ratio,abs_neg,abs_div,abs_mul,abs_mul,abs_of_pos hp,
      abs_of_pos (Real.exp_pos _),abs_of_pos (by positivity : 0 < 1+q k)]
    refine (div_le_self (by positivity) (by linarith : 1 ≤ 1+q k)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ |coeff k| * q k by positivity)]
  simp only [term,abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  rw [← mul_assoc]
  exact mul_le_mul hc (power_decrease hn k) (by positivity) (by positivity)

lemma tail_bound {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    |seriesPart n - approx k n| ≤ 2 * |term k n| := by
  have hfin (r : ℕ) (hr : k ≤ r) :
      |approx r n - approx k n| + 2*|term r n| ≤ 2*|term k n| := by
    induction r, hr using Nat.le_induction with
    | base => simp
    | succ r _ ih =>
      rw [approx_succ,add_sub_right_comm]
      linarith only [ih,term_half hn r,abs_add_le (approx r n - approx k n) (term r n)]
  apply le_of_tendsto ((approx_limit n).sub (tendsto_const_nhds (x:=approx k n))).abs
  filter_upwards [eventually_ge_atTop k] with r hr
  exact (le_add_of_nonneg_right (by positivity)).trans (hfin r hr)

lemma first_omitted {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    |seriesPart n - approx k n - term k n| ≤ 4*q k*|term k n| := by
  rw [sub_sub,← approx_succ]
  linarith only [tail_bound hn (k+1),term_shrink hn k]

lemma exact_size {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (-1:ℝ)^k * term k n = D k * ((n:ℝ)*exp (X n k)) := by
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  rw [term,exponent,Real.rpow_add hp,Real.rpow_one,Real.rpow_def_of_pos hp,
    D,X,Real.exp_sub]
  field_simp

lemma term_size {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    |term k n| = D k * ((n:ℝ)*exp (X n k)) := by
  have he := congrArg abs (exact_size hn k)
  rwa [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_pos (mul_pos (D_pos k) (mul_pos (Nat.cast_pos.mpr hn) (Real.exp_pos _)))] at he

/-- The signed tail after division by the natural size of the first omitted term. -/
def relative (n k : ℕ) := (-1:ℝ)^k * (seriesPart n - approx k n) / ((n:ℝ)*exp (X n k))

theorem uniform_tail {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    |relative n k - D k| ≤ 4 * q k * D k := by
  have hp : 0 < (n:ℝ) * exp (X n k) := mul_pos (Nat.cast_pos.mpr hn) (Real.exp_pos _)
  rw [relative,div_sub' hp.ne',mul_comm _ (D k),← exact_size hn,← mul_sub,abs_div,abs_of_pos hp,
    abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,div_le_iff₀ hp]
  have h := first_omitted hn k
  rwa [term_size hn,← mul_assoc (4*q k)] at h

lemma q_limit : Tendsto q atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)).comp (tendsto_add_atTop_nat 2)

/-- The input n and the truncation length need not grow at related rates. -/
theorem uniform_limit {N R : ℕ → ℕ} (hn : Tendsto N atTop atTop)
    (hr : Tendsto R atTop atTop) :
    Tendsto (fun j => relative (N j) (R j)) atTop (𝓝 amplitude) := by
  have hD := D_limit.comp hr
  have hz : Tendsto (fun j => 4 * q (R j) * D (R j)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul,Function.comp_def] using
      ((q_limit.comp hr).const_mul 4).mul hD
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hD.sub hz)
    (by simpa only [add_zero] using hD.add hz) ?_ ?_
  · filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
    change D (R j) - 4 * q (R j) * D (R j) ≤ relative (N j) (R j)
    linarith only [(abs_le.mp (uniform_tail hj (R j))).1]
  · filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
    change relative (N j) (R j) ≤ D (R j) + 4 * q (R j) * D (R j)
    linarith only [(abs_le.mp (uniform_tail hj (R j))).2]

/-- The signed error remaining after r powers and the oscillatory correction. -/
def after (b : ℕ → ℕ) (n r : ℕ) :=
  (-1:ℝ)^r * (((n:ℝ)^2/2 - b n - approx r n - n*oscillation (start n)) / n)

lemma comparison {b : ℕ → ℕ} (hb : FollowsRule b) {N : ℕ → ℕ}
    (hn : Tendsto N atTop atTop) (R : ℕ → ℕ) :
    Tendsto (fun j => after b (N j) (R j) - relative (N j) (R j)*exp (X (N j) (R j)))
      atTop (𝓝 0) := by
  have ht := (fine_of_rule hb).comp hn
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply (tendsto_zero_iff_norm_tendsto_zero.mp ht).congr'
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
  dsimp only [Function.comp_apply]
  have hp : 0 < (N j:ℝ) := Nat.cast_pos.mpr hj
  have he : after b (N j) (R j) - relative (N j) (R j)*exp (X (N j) (R j)) =
      (-1:ℝ)^(R j) * (((N j:ℝ)^2/2 - b (N j) - seriesPart (N j) -
        N j * oscillation (start (N j))) / N j) := by
    unfold after relative
    field_simp
    ring
  rw [he,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]

/-- A moving truncation has error o(n) precisely on the low side of the window. -/
theorem criterion {b : ℕ → ℕ} (hb : FollowsRule b) {N R : ℕ → ℕ}
    (hn : Tendsto N atTop atTop) (hr : Tendsto R atTop atTop) :
    Tendsto (fun j => after b (N j) (R j)) atTop (𝓝 0) ↔
      Tendsto (fun j => X (N j) (R j)) atTop atBot := by
  have hD := uniform_limit hn hr
  have h := comparison hb hn R
  constructor
  · intro h0
    have ht := (h0.sub h).div hD amplitude_pos.ne'
    have he : Tendsto (fun j => exp (X (N j) (R j))) atTop (𝓝 0) := by
      rw [sub_self,zero_div] at ht
      apply ht.congr'
      filter_upwards [hD.eventually (lt_mem_nhds amplitude_pos)] with i hi
      rw [Pi.div_apply,sub_sub_cancel,mul_div_cancel_left₀ _ hi.ne']
    apply tendsto_atBot.2
    intro t
    filter_upwards [he.eventually (gt_mem_nhds (exp_pos t))] with j hj
    exact (Real.exp_lt_exp.mp hj).le
  · intro hx
    have hf := h.add (hD.mul (Real.tendsto_exp_atBot.comp hx))
    simpa only [Function.comp_def,sub_add_cancel,mul_zero,add_zero] using hf

/-- Throughout a bounded transition window the leading constant persists. -/
theorem transition {b : ℕ → ℕ} (hb : FollowsRule b) {N R : ℕ → ℕ}
    (hn : Tendsto N atTop atTop) (hr : Tendsto R atTop atTop)
    {v : ℝ} (hx : Tendsto (fun j => X (N j) (R j)) atTop (𝓝 v)) :
    Tendsto (fun j => after b (N j) (R j)) atTop (𝓝 (amplitude * exp v)) := by
  have ht := (comparison hb hn R).add ((uniform_limit hn hr).mul hx.rexp)
  simpa only [sub_add_cancel,zero_add] using ht

end
end Quet.Cut
