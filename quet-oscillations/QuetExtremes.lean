module

public import QuetFine
public import QuetLower

@[expose] public section

/-!
# Both running extremes, with a bounded error

On square-root scale k the two descendants cost only a bounded amount
more than a total spread k/4. The wave expansion bounds either sign
by k/8 plus a constant. Inverting k 2^k gives the secondary logarithm.
-/

namespace Quet
open Real Filter Topology Finset Means
noncomputable section

lemma signs (r : ℕ) : |∑ i ∈ range r, (-1:ℝ)^i| ≤ 1 := by
  have hg := geom_sum_mul (-1:ℝ) r
  have hh : |(-1:ℝ)^r| ≤ 1 := by simp
  rw [abs_le] at hh ⊢
  constructor <;> linarith only [hh,hg]

lemma waves_envelope {x : ℝ} (hx : 1 ≤ x) (r : ℕ) :
    |waveSum x r| ≤ (r:ℝ)/8 + 1/24 := by
  have hi (k : ℕ) (_ : k ∈ range r) :
      |(-1:ℝ)^k*ripple (zoom x k) - (-1:ℝ)^k*(1/24)| ≤ 1/8 := by
    rw [← mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_le]
    constructor <;> linarith only [ripple_range (zoom_ge hx k)]
  have hh := (abs_sum_le_sum_abs _ _).trans (sum_le_sum hi)
  rw [sum_sub_distrib,← sum_mul,sum_const,card_range,nsmul_eq_mul] at hh
  have hs := signs r
  unfold waveSum
  rw [abs_le] at hs hh ⊢
  constructor <;> linarith only [hh,hs]

lemma mix_envelope {x : ℝ} (hx : 1 ≤ x) (k : ℕ) : |mix x k| ≤ 64 := by
  have hc : ∀ t ∈ Set.Icc 1 (zoom x k), |carrier t| ≤ 1 := by
    intro t ht
    simp only [carrier,Pi.sub_apply,abs_le]
    constructor <;> linarith only [ripple_range ht.1]
  exact (uniform k (by norm_num) carrier_regular (zoom_ge hx k)
    (by norm_num : (0:ℝ) ≤ 1) hc).trans_eq (by ring)

lemma oscillation_envelope {x : ℝ} (hx : 1 ≤ x) :
    |oscillation x| ≤ (depth x:ℝ)/8 + 129 := by
  let r := depth x - 1
  have hi : |(-1:ℝ)^r*(mix x r - mix x (r+1))| ≤ 128 := by
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact (abs_sub _ _).trans (by linarith only [mix_envelope hx r,mix_envelope hx (r+1)])
  have hs := waves_envelope hx r
  have hh : (r:ℝ) ≤ depth x := by exact_mod_cast Nat.sub_le _ _
  change |waveSum x r - 1/18 + (-1:ℝ)^r*(mix x r - mix x (r+1))| ≤ _
  rw [abs_le] at hi hs ⊢
  constructor <;> linarith only [hi,hs,hh]

theorem depth_envelope : ∃ K : ℝ, 0 < K ∧ ∀ n : ℕ,
    |e n| ≤ (depth (start n):ℝ)/8 + K := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((fine_limit.eventually
    (Metric.ball_mem_nhds _ (show (0:ℝ) < 1 by norm_num))).and (eventually_ge_atTop 3))
  let S := ∑ i ∈ range N, |e i|
  have hs : 0 ≤ S := by unfold S; positivity
  refine ⟨S+130,by linarith,?_⟩
  intro n
  by_cases hn : n < N
  · have hh : |e n| ≤ S := single_le_sum (f := fun i => |e i|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr hn)
    linarith [Nat.cast_nonneg (α := ℝ) (depth (start n))]
  obtain ⟨hh,h3⟩ := hN n (by omega)
  rw [Real.dist_eq,sub_zero] at hh
  have ht := oscillation_envelope (start_ge h3)
  rw [abs_lt] at hh
  rw [abs_le] at ht ⊢
  constructor <;> linarith only [hh,ht,hs]

def capacity (k : ℕ) := (2:ℝ)^k*(25*k)

lemma depth_capacity {n k : ℕ} (hn : 1 ≤ n) (hc : scale n ≤ capacity k) :
    depth (start n) ≤ k+5 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < start n := by
    have hi : 1 < √(1+18*(n:ℝ)) := by
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 1+18*(n:ℝ)), Real.sqrt_nonneg (1+18*(n:ℝ))]
    unfold start
    positivity
  have ht : start n ≤ n := by linarith [clock_lo (start n),clock_start n]
  apply depth_le
  have hl := Real.log_le_log hs ht
  have hh := threshold_lower (k+5)
  rw [pow_add,Nat.cast_add,Nat.cast_ofNat] at hh
  unfold scale capacity at hc
  linarith only [hc,hl,hh,show 0 ≤ (2:ℝ)^k*k by positivity,show 0 ≤ (2:ℝ)^k by positivity]

lemma scale_reflect {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (h : scale n ≤ scale m) :
    n ≤ m := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  exact_mod_cast (Real.log_le_log_iff hn' hm').mp (by unfold scale at h; linarith)

lemma capacity_cover {n : ℕ} (hn : 50 ≤ scale n) :
    ∃ k : ℕ, 1 ≤ k ∧ capacity k ≤ scale n ∧ scale n < capacity (k+1) := by
  have hh : ∃ i : ℕ, scale n < capacity i := by
    obtain ⟨i,hi⟩ := exists_nat_gt (scale n)
    exact ⟨i,hi.trans_le ((by linarith [Nat.cast_nonneg (α := ℝ) i] :
      (i:ℝ) ≤ 25*i).trans (le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))))⟩
  have hh' := Nat.find_spec hh
  generalize he : Nat.find hh = r at hh'
  obtain ⟨k,rfl⟩ : ∃ k, r = k+1 := by
    cases r with
    | zero => norm_num [capacity] at hh'; linarith
    | succ k => exact ⟨k,rfl⟩
  have hk : 1 ≤ k := by
    by_contra! h
    have : k = 0 := by omega
    subst k
    norm_num [capacity] at hh'
    linarith
  exact ⟨k,hk,le_of_not_gt (Nat.find_min hh (by omega : k < Nat.find hh)),hh'⟩

/-- Base of the upper and lower extreme values, using natural logarithms. -/
def ridge (n : ℕ) := (log (log (n:ℝ)) - log (log (log (n:ℝ)))) / (8*log 2)

lemma invert_capacity {n k : ℕ} (hk : 1 ≤ k) (h1 : capacity k ≤ scale n)
    (h2 : scale n < capacity (k+1)) : |ridge n - (k:ℝ)/8| ≤ 4 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkp : (0:ℝ) < k := by linarith
  have hb := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)
  have hc := one_le_mul_of_one_le_of_one_le hb hk'
  unfold capacity scale at h1 h2
  rw [pow_succ,Nat.cast_succ] at h2
  have hl : (2:ℝ)^k*k ≤ log n := by linarith only [hc,h1]
  have hr : log (n:ℝ) ≤ (2:ℝ)^7*((2:ℝ)^k*k) := by
    linarith only [h2,hb,hc,le_mul_of_one_le_right (by positivity : 0 ≤ (2:ℝ)^k) hk']
  have hp : 0 < log (n:ℝ) := by linarith only [hl,hc]
  have hh := Real.log_le_log (by positivity) hl
  have hi := Real.log_le_log hp hr
  rw [Real.log_mul (by positivity) hkp.ne',Real.log_pow] at hh
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) hkp.ne',
    Real.log_pow,Real.log_pow] at hi
  push_cast at hh hi
  have ha := Means.half_log_two
  have hu : log (2:ℝ) ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]
  have hf : (k:ℝ)/2 ≤ log (log (n:ℝ)) := by
    linarith only [hh,Real.log_nonneg hk',mul_le_mul_of_nonneg_left ha hkp.le]
  have hg : log (log (n:ℝ)) ≤ 2^4*(k:ℝ) := by
    linarith only [hi,hu,Real.log_le_sub_one_of_pos hkp,hk',mul_le_mul_of_nonneg_left hu hkp.le]
  have hv := Real.log_le_log (by positivity) hf
  have hw := Real.log_le_log (by linarith only [hf,hkp]) hg
  rw [Real.log_div hkp.ne' (by norm_num)] at hv
  rw [Real.log_mul (by positivity) hkp.ne',Real.log_pow] at hw
  push_cast at hw
  have h0 : 0 < 8*log (2:ℝ) := by linarith
  rw [abs_le,ridge]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ h0]
    linarith only [hh,hw,ha]
  · rw [sub_le_iff_le_add,div_le_iff₀ h0]
    linarith only [hi,hv,ha]

/-- Both signs of the normalized error attain the same two logarithmic
terms within a bounded error. The points need not coincide. -/
def BothExtremes (f : ℕ → ℝ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop,
    (∀ i : ℕ, 1 ≤ i → i ≤ N → |f i| ≤ ridge N + K) ∧
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ N ∧ ridge N - K ≤ f i) ∧
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ N ∧ ridge N - K ≤ -f i)

theorem extremes : BothExtremes e := by
  obtain ⟨A,hA,hU⟩ := depth_envelope
  obtain ⟨D,hD,hL⟩ := opposite_excursions
  refine ⟨A+D+6,by positivity,?_⟩
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1,ht.eventually (eventually_ge_atTop 49)] with N hN hlog
  change 49 ≤ log (N:ℝ) at hlog
  obtain ⟨k,hk,hk₁,hk₂⟩ := capacity_cover (show 50 ≤ scale N by unfold scale; linarith)
  have hh := invert_capacity hk hk₁ hk₂
  rw [abs_le] at hh
  have hu (i : ℕ) (hi : 1 ≤ i) (hi' : i ≤ N) : |e i| ≤ (k:ℝ)/8+A+1 := by
    have hd := depth_capacity hi ((scale_mono hi hi').trans hk₂.le)
    have hl : (depth (start i):ℝ) ≤ k+1+5 := by exact_mod_cast hd
    linarith only [hU i,hl]
  constructor
  · intro i hi hi'
    linarith only [hu i hi hi',hh,hD]
  obtain ⟨p,q,hp,hq,hl,hr,hd⟩ := hL k hk
  have hp' := hk.trans hp
  have hq' := hk.trans hq
  have hpN := scale_reflect hp' hN (hl.trans hk₁)
  have hqN := scale_reflect hq' hN (hr.trans hk₁)
  have he := abs_le.mp (hu p hp' hpN)
  have hf := abs_le.mp (hu q hq' hqN)
  exact ⟨⟨p,hp',hpN,by linarith only [hf,hd,hh]⟩,
    ⟨q,hq',hqN,by linarith only [he,hd,hh]⟩⟩

end
end Quet
