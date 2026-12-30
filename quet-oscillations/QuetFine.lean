module

public import QuetScales

@[expose] public section

/-!
# Expansion including the oscillatory term of order n

The cascade is retained only at the two transition scales. All earlier
terms are values of one centered parabola and one initial constant.
-/

namespace Quet
open Real Filter Topology Finset Means
noncomputable section

def mix (x : ℝ) (k : ℕ) := cascade 2 k carrier (zoom x k)
def mixedSum (x : ℝ) (r : ℕ) := ∑ k ∈ range r, (-1:ℝ)^k * mix x k
def waveSum (x : ℝ) (r : ℕ) := ∑ k ∈ range r, (-1:ℝ)^k * ripple (zoom x k)

lemma alternating (x : ℝ) (r : ℕ) :
    profile x - mixedSum x r =
      (∑ k ∈ range r, (-1:ℝ)^k * cascade 2 k noise (zoom x k)) +
        (-1:ℝ)^r * cascade 2 r profile (zoom x r) := by
  unfold mixedSum mix
  induction r with
  | zero => simp [cascade,zoom]
  | succ r ih =>
    rw [sum_range_succ,sum_range_succ,pow_succ, show zoom x (r+1) = √(zoom x r) from rfl]
    linarith only [ih,congrArg (fun t : ℝ => (-1:ℝ)^r*t) (cascade_step r (zoom x r))]

lemma fine_tail {x : ℝ} (hx : 1 ≤ x) :
    |cascade 2 (depth x+1) profile (zoom x (depth x+1))| ≤
      (4608+512*|profile 1|) * decay x := by
  let u := zoom x (depth x)
  have hu : 1 ≤ u := zoom_ge hx _
  have hp : 0 < u := by linarith
  have hv : 0 < √(√u) := by positivity
  have hh : √(√u)*√(√u) ≤ 2^depth x := by
    rw [← sq,Real.sq_sqrt (by positivity)]
    exact zoom_end hx
  have hd : 1/√(√u) ≤ decay x := by
    apply one_div_le_one_div_of_le (by change 0 < u^(1/8:ℝ); positivity)
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_exponent_le hu (by norm_num)
  have ht : 9216*√(√u)/2^(depth x+1) ≤ 4608*(1/√(√u)) := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hv,pow_succ]
    linarith only [hh]
  rw [zoom]
  refine (concentrated (depth x) (Real.one_le_sqrt.mpr hu)).trans ?_
  rw [add_mul]
  apply add_le_add (ht.trans (mul_le_mul_of_nonneg_left hd (by norm_num)))
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

def fineConstant (C : ℝ) := 1024*allowance C+4608+512*|profile 1|

lemma fine_error {x C : ℝ} (hc : Envelope C) (hx : 1 ≤ x) :
    |profile x - mixedSum x (depth x + 1)| ≤
      fineConstant C * (((depth x:ℝ)+1)*decay x) := by
  have hp := hc.allowance_pos
  have h0 := decay_pos hx
  have hi : ∀ k ∈ range (depth x+1),
      |(-1:ℝ)^k * cascade 2 k noise (zoom x k)| ≤ 1024*allowance C * decay x := by
    intro k hk
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    have hz := noise_through k hc (zoom x k) (zoom_ge hx k)
    have hh := zoom_anti hx (show k ≤ depth x from Nat.lt_succ_iff.mp (mem_range.mp hk))
    have hy : 0 < zoom x (depth x) := by linarith [zoom_ge hx (depth x)]
    rw [decay,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.le hh (by norm_num))
      (abs_nonneg _)).trans hz
  rw [alternating]
  refine (abs_add_le _ _).trans (add_le_add (abs_sum_le_sum_abs _ _) le_rfl |>.trans ?_)
  have hs := sum_le_sum hi
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ] at hs
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  have hh := fine_tail hx
  have hh' : 0 ≤ (4608+512*|profile 1|)*(depth x:ℝ)*decay x := by positivity
  unfold fineConstant
  linarith only [hs,hh,hh']

lemma mixed_limit : Tendsto (fun n : ℕ => e n - mixedSum (start n) (depth (start n)+1))
    atTop (𝓝 0) := by
  obtain ⟨C,hc⟩ := envelope_exists
  have hh := accumulated_decay.const_mul (fineConstant C)
  rw [mul_zero] at hh
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hh
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [Real.norm_eq_abs,← profile_start n]
  exact fine_error hc (start_ge hn)

def direct (x : ℝ) (k : ℕ) :=
  if k = 0 then ripple x - 1/18 else ripple (zoom x k)

lemma direct_bound {x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    |mix x k - direct x k| ≤ 22000*2^k/√(zoom x k) := by
  by_cases h : k = 0
  · subst k
    simp only [mix,zoom,cascade,direct,ite_true,carrier,Pi.sub_apply,sub_self,abs_zero]
    positivity
  simpa only [mix,direct,ite_eq_right h,add_zero] using transmitted k (zoom_ge hx k)

lemma direct_sum {x : ℝ} (hx : 1 ≤ x) {r : ℕ} (hr : 1 ≤ r) :
    |mixedSum x r - (waveSum x r - 1/18)| ≤ 22000 * 2^r / zoom x r := by
  have hi : waveSum x r - 1/18 = ∑ k ∈ range r, (-1:ℝ)^k * direct x k := by
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    rw [waveSum,sum_range_succ',sum_range_succ']
    simp only [direct, Nat.succ_ne_zero, ite_false, ite_true,zoom,pow_zero,one_mul]
    ring
  have hp : 0 < zoom x r := by linarith [zoom_ge hx r]
  rw [hi,mixedSum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hh (k : ℕ) (hk : k ∈ range r) :
      |(-1:ℝ)^k * mix x k - (-1:ℝ)^k * direct x k| ≤ 22000/zoom x r * 2^k := by
    have hu : zoom x r ≤ √(zoom x k) := zoom_anti hx (show k+1 ≤ r from mem_range.mp hk)
    rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact (direct_bound hx k).trans ((div_le_div_of_nonneg_left
      (by positivity) hp hu).trans_eq (by ring))
  refine (sum_le_sum hh).trans ?_
  rw [← Finset.mul_sum]
  have hg := geom_sum_mul (2:ℝ) r
  norm_num at hg
  rw [hg]
  exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num : (0:ℝ) ≤ 1))
    (by positivity : 0 ≤ 22000/zoom x r)).trans_eq (by ring)

/-- The two transition values are the only terms requiring averages. -/
def oscillation (x : ℝ) :=
  let r := depth x - 1
  waveSum x r - 1/18 + (-1:ℝ)^r * (mix x r - mix x (r+1))

lemma transition_error {x : ℝ} (hx : 1 ≤ x) (hk : 2 ≤ depth x) :
    |mixedSum x (depth x + 1) - oscillation x| ≤ 22000 * decay x := by
  let r := depth x - 1
  have hr : 1 ≤ r := by unfold r; omega
  have he : depth x = r+1 := by unfold r; omega
  have hh : mixedSum x (depth x + 1) - oscillation x =
      mixedSum x r - (waveSum x r - 1/18) := by
    change mixedSum x (depth x + 1) -
      (waveSum x r - 1/18 + (-1:ℝ)^r * (mix x r - mix x (r+1))) = _
    rw [he,mixedSum,sum_range_succ,sum_range_succ,mixedSum,pow_succ]
    ring
  rw [hh]
  have hu := zoom_ge hx (depth x)
  have hz : (2:ℝ)^r < zoom x (depth x) := by
    have hi := zoom_before hx (show r < depth x by omega)
    rwa [he,zoom]
  have hv : zoom x r = zoom x (depth x)^2 := by
    rw [he,zoom,Real.sq_sqrt (by linarith [zoom_ge hx r])]
  refine (direct_sum hx hr).trans ?_
  have ht : 0 < zoom x (depth x) := by linarith
  have hb : (zoom x (depth x))^(1/8:ℝ) ≤ zoom x (depth x) :=
    (Real.rpow_le_rpow_of_exponent_le hu (show (1/8:ℝ) ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  rw [hv,decay,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul hz.le hb (by positivity) ht.le]

lemma correction_limit :
    Tendsto (fun n : ℕ => mixedSum (start n) (depth (start n)+1) - oscillation (start n))
      atTop (𝓝 0) := by
  have ht := accumulated_decay.const_mul 22000
  rw [mul_zero] at ht
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ ht
  filter_upwards [eventually_ge_atTop 3,depth_tends.eventually (eventually_ge_atTop 2)] with n hn hk
  rw [Real.norm_eq_abs]
  exact (transition_error (start_ge hn) hk).trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (decay_pos (start_ge hn)).le
      (by linarith [Nat.cast_nonneg (α := ℝ) (depth (start n))])) (by norm_num))

/-- Complete the dyadic expansion to a remainder which is little-o of n. -/
theorem fine_limit :
    Tendsto (fun n : ℕ => e n - oscillation (start n)) atTop (𝓝 0) := by
  have hh := mixed_limit.add correction_limit
  rw [zero_add] at hh
  exact hh.congr (fun n => by ring)

theorem fine_of_rule {b : ℕ → ℕ} (hb : FollowsRule b) :
    Tendsto (fun n : ℕ => ((n:ℝ)^2/2 - b n - seriesPart n - n*oscillation (start n)) / n)
      atTop (𝓝 0) := by
  apply fine_limit.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [hb.unique hn,e,remainder,gap,sub_div _ ((n:ℝ)*_),mul_div_cancel_left₀ _ hp.ne']

end
end Quet
