import Variation.AmplifyLoss
import Variation.Likely

/-!
# Failure below the growth exponent is smaller than every inverse power

Choose the power first. A sufficiently small fixed failure probability
at order s is amplified to at most (Bs/n)^p at every larger order n.
Use the high-probability lower exponent only at the starting order.
-/

noncomputable section
namespace Variation
open Real Filter
open scoped Topology

theorem amplify_from {B s p : ℕ} {z : ℝ}
    (hb : 2 ≤ B) (big : 8 * ((2:ℝ)^p + childFee p) ≤ B)
    (hs : 0 < s) (q : loss z s s ≤ initialError p B)
    (n : ℕ) (hn : 0 < n) :
    (n:ℝ)^p * loss z n n ≤ ((B:ℝ)*s)^p := by
  have a : 0 < B := by omega
  have hc : 1 ≤ ((B:ℝ)*s)^p :=
    one_le_pow₀ (by exact_mod_cast (show 1 ≤ B*s from Nat.mul_pos a hs))
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases low : n ≤ B*s
    · exact (mul_le_of_le_one_right (by positivity) (loss_le z hn hn)).trans
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast low) _)
    let i := n/B
    have floor : B*i ≤ n := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
    have ceil : n < B*(i+1) := Nat.lt_mul_div_succ _ a
    have large : s ≤ i := by
      apply (Nat.le_div_iff_mul_le a).mpr
      rw [mul_comm]
      exact (lt_of_not_ge low).le
    have wide : n ≤ 2*B*i := by
      rw [Nat.mul_comm 2 B,mul_assoc]
      exact ceil.le.trans (Nat.mul_le_mul_left B (by omega))
    exact amplify_loss (fun j pj hj => ih j hj pj) hc hb big (hs.trans_le large) floor wide
      ((loss_mono hs large large z).trans q)

theorem starting_error {b a θ : ℝ} (ha : 0 < a) (ag : a < γ)
    (ht : 0 < θ) (small : b ≤ θ*a) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, loss ((n:ℝ)^b) ⌈(n:ℝ)^θ⌉₊ ⌈(n:ℝ)^θ⌉₊ ≤ ε := by
  have u := (lower_likely ag).eventually (lt_mem_nhds (show 1-ε < 1 by linarith))
  have v : Tendsto (fun n : ℕ => ⌈(n:ℝ)^θ⌉₊) atTop atTop :=
    tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop)
  filter_upwards [v.eventually u,v.eventually (eventually_gt_atTop 0),
    eventually_ge_atTop 1] with n h p pn
  let s := ⌈(n:ℝ)^θ⌉₊
  have w : (n:ℝ)^b ≤ (s:ℝ)^a := by
    apply (rpow_le_rpow_of_exponent_le (by exact_mod_cast pn : 1 ≤ (n:ℝ)) small).trans
    rw [rpow_mul (by positivity)]
    exact rpow_le_rpow (by positivity) (Nat.le_ceil _) ha.le
  rw [loss_eq _ p p]
  rw [← success_same] at h
  linarith only [h, success_threshold s w]

/-- Uniformly in all sufficiently large tree orders, the lower-tail error is
smaller than each prescribed negative power. No subsequence is used here. -/
theorem low_error {b : ℝ} (hb : b < γ) (L : ℝ) :
    ∀ᶠ n : ℕ in atTop, loss ((n:ℝ)^b) n n ≤ (n:ℝ)^(-L) := by
  obtain ⟨a,lo,hi⟩ := exists_between (max_lt hb γ_pos)
  have p : 0 < a := (le_max_right b 0).trans_lt lo
  obtain ⟨θ,lower,upper⟩ := exists_between
    ((div_lt_iff₀ p).mpr (show max b 0 < 1*a by simpa using lo))
  have th : 0 < θ := lt_of_le_of_lt (div_nonneg (le_max_right _ _) p.le) lower
  have small := (le_max_left b 0).trans ((div_lt_iff₀ p).mp lower).le
  obtain ⟨k,hk⟩ := exists_nat_gt (L/(1-θ))
  rw [div_lt_iff₀ (by linarith : 0 < 1-θ)] at hk
  obtain ⟨B,q⟩ := exists_nat_gt (max 2 (8*((2:ℝ)^k+childFee k)))
  have bl : 2 < (B:ℝ) := (le_max_left _ _).trans_lt q
  have big := (le_max_right _ _).trans q.le
  have hB : 2 ≤ B := by exact_mod_cast bl.le
  have bp : 0 < B := by omega
  have cost : θ*k < -L+(k:ℝ) := by linarith
  filter_upwards [starting_error p hi th small (initialError_pos k bp),
    absorb cost (by positivity : 0 < (2*(B:ℝ))^k),eventually_ge_atTop 1] with n w t hn
  have pn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have g : 1 ≤ (n:ℝ)^θ := one_le_rpow (by exact_mod_cast hn) th.le
  have sc := Nat.le_ceil ((n:ℝ)^θ)
  have pos : 0 < ⌈(n:ℝ)^θ⌉₊ := by exact_mod_cast (zero_lt_one.trans_le (g.trans sc))
  apply le_of_mul_le_mul_left _ (pow_pos pn k)
  refine (amplify_from hB big pos w n hn).trans ?_
  have j : (B:ℝ)*↑⌈(n:ℝ)^θ⌉₊ ≤ 2*B*(n:ℝ)^θ := by
    have up := Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)^θ)
    linarith only [mul_le_mul_of_nonneg_left (show (⌈(n:ℝ)^θ⌉₊:ℝ) ≤ 2*(n:ℝ)^θ by
      linarith) (Nat.cast_nonneg (α := ℝ) B)]
  refine (pow_le_pow_left₀ (by positivity) j k).trans ?_
  rw [mul_pow]
  rw [rpow_mul_natCast pn.le, rpow_add pn,rpow_natCast] at t
  rwa [mul_comm ((n:ℝ)^k)]

end Variation
