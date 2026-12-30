module

public import QuetConcentration

@[expose] public section

/-!
# Transmission of the wave

Up to depth k the oscillating part loses at most O(2^k/√x).
The common mean is removed by the very first difference.
-/

namespace Quet
open Real Filter Topology Set
noncomputable section

def carrier : ℝ → ℝ := ripple - fun _ => 1/18

lemma carrier_regular : Means.Regular carrier :=
  ripple_cont.continuousOn.sub continuousOn_const

lemma signal_split : signal = carrier + noise := by
  funext x
  simp only [carrier,noise,Pi.add_apply,Pi.sub_apply]
  ring

namespace Means
variable {a x C : ℝ}

lemma ripple_decays : Decays (1/2) 7 (avg 1 ripple) := by
  intro x hx
  rw [← Real.sqrt_eq_rpow]
  have hx' : 0 < x := by linarith
  exact (le_div_iff₀ (by positivity : 0 < √x)).mp (ripple_avg hx)

lemma ripple_mean (ha : 1 < a) : Decays (1/2) (21*a) (avg a ripple) := by
  intro x hx
  have hx' : 0 < x := by linarith
  have hs := ripple_decays x hx
  have hh := avg_weighted ha.le le_rfl (avg_regular _ ripple_cont.continuousOn)
    (by norm_num) ripple_decays x hx
  have he : avg a ripple x = a*avg 1 ripple x - (a-1)*avg a (avg 1 ripple) x := by
    rw [mixed ha.ne ripple_cont.continuousOn]
    rw [mul_div_cancel₀ _ (sub_pos.mpr ha).ne']
    ring
  rw [he]
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (show 0 < a by linarith),abs_of_pos (sub_pos.mpr ha)]
  linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ a by linarith),
    mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr ha.le)]

lemma ripple_through (k : ℕ) :
    Decays (1/2) (21504*(2^k-1)) (cascade 2 k ripple - ripple) := by
  induction k with
  | zero =>
    intro x _
    simp [cascade]
  | succ k ih =>
    have ha : (1:ℝ) < 2*2^k := by
      linarith [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)]
    have hh := weighted k (by norm_num : (1:ℝ) ≤ 2) le_rfl
      (avg_regular _ ripple_cont.continuousOn) (by positivity) (ripple_mean ha)
    have he : cascade 2 (k+1) ripple - ripple =
        (cascade 2 k ripple - ripple) - cascade 2 k (avg (2*2^k) ripple) := by
      rw [cascade_last _ _ ripple_cont.continuousOn,
        show cut (2*2^k) ripple = ripple - avg (2*2^k) ripple from rfl,
        cascade_sub _ _ ripple_cont.continuousOn (avg_regular _ ripple_cont.continuousOn)]
      abel
    rw [he]
    intro x hx
    exact ((ih.sub hh) x hx).trans_eq (by ring)

lemma transmitted (k : ℕ) (hx : 1 ≤ x) :
    |cascade 2 k carrier x - ripple x| ≤ 22000*2^k/√x + (if k = 0 then 1 else 0) := by
  cases k with
  | zero =>
    simp only [cascade,carrier,Pi.sub_apply,sub_sub_cancel_left]
    have : 0 ≤ 22000 * (2:ℝ)^0/√x := by positivity
    norm_num at *
    linarith
  | succ k =>
    have hs := ripple_through (k+1) x hx
    rw [Pi.sub_apply,← Real.sqrt_eq_rpow] at hs
    have hc := cascade_const (1/18) k x hx
    rw [← Real.sqrt_eq_rpow,abs_of_pos (by norm_num : (0:ℝ) < 1/18)] at hc
    rw [carrier,cascade_sub _ _ ripple_cont.continuousOn continuousOn_const,Pi.sub_apply,
      ite_eq_right (Nat.succ_ne_zero k),add_zero,le_div_iff₀ (show 0 < √x by
        linarith [Real.one_le_sqrt.mpr hx])]
    have hv : 0 ≤ (2:ℝ)^(k+1) := by positivity
    have hr := Real.sqrt_nonneg x
    rw [← abs_of_nonneg hr,← abs_mul] at hc hs ⊢
    rw [abs_le] at hs hc ⊢
    constructor <;> linarith only [hs,hc,hv]

lemma cascade_step (k : ℕ) (x : ℝ) :
    cascade 2 k profile x + cascade 2 (k+1) profile (√x) =
      cascade 2 k carrier x + cascade 2 k noise x := by
  have he : cascade 2 k signal x = cascade 2 k profile x + cascade 2 (k+1) profile (√x) := by
    rw [show signal = profile + pull (cut 2 profile) from rfl,
      cascade_add _ _ profile_regular (pull_regular (cut_regular _ profile_regular)),
      Pi.add_apply, cascade_pull _ _ (cut_regular _ profile_regular), pull,cascade]
  rw [← he,signal_split,cascade_add _ _ carrier_regular noise_regular,Pi.add_apply]

lemma noise_through (k : ℕ) (hc : Envelope C) :
    Decays (1/8) (1024*allowance C) (cascade 2 k noise) := by
  have ht := hc.allowance_pos
  rw [show (1024:ℝ)*allowance C = 512*(2*allowance C) by ring]
  exact weighted k (by norm_num) (by norm_num) noise_regular (by positivity)
    (fun _ hx => noise_decay hc hx)

end Means

end
end Quet
