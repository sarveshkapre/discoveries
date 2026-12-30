module

public import QuetForcing

@[expose] public section

/-!
# Uniform estimates with a decaying weight

A power weight x^s, with 0 ≤ s ≤ 1/2, passes through the entire
chain of differences at bounded cost. The bound is independent of
the order of the last mean.
-/

namespace Quet.Means
open Real Filter Topology Set intervalIntegral MeasureTheory
noncomputable section

variable {a s x B : ℝ} {f : ℝ → ℝ}

def Decays (s B : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, 1 ≤ x → |f x| * x^s ≤ B

lemma Decays.sub {g : ℝ → ℝ} {D : ℝ} (h : Decays s B f) (h' : Decays s D g) :
    Decays s (B+D) (f-g) := by
  intro x hx
  have hx' : 0 < x := by linarith
  rw [Pi.sub_apply]
  exact (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)).trans
    (by rw [add_mul]; exact add_le_add (h _ hx) (h' _ hx))

lemma avg_weighted (ha : 1 ≤ a) (hs : s ≤ 1/2) (hf : Regular f)
    (hc : 0 ≤ B) (hb : Decays s B f) : Decays s (2*B) (avg a f) := by
  intro x hx
  have hx' : 0 < x := by linarith
  have ha' : 0 < a := by linarith
  have hp : 0 < a-s := by linarith
  have hi : |∫ t in (1:ℝ)..x, a*t^(a-1)*f t| ≤
      ∫ t in (1:ℝ)..x, (a*B)*t^(a-s-1) := by
    refine (abs_integral_le_integral_abs hx).trans ?_
    have hi' : ContinuousOn (fun t : ℝ => (a*B)*t^(a-s-1)) (uIcc 1 x) :=
      continuousOn_const.mul (continuousOn_id.rpow_const
        (fun _ ht => Or.inl (ne_of_gt (pos_interval hx' ht))))
    apply integral_mono_on hx (integrable a hf hx').abs hi'.intervalIntegrable
    intro t ht
    have ht' : 0 < t := by linarith [ht.1]
    rw [abs_mul,abs_of_pos (by positivity : 0 < a*t^(a-1)), show a-s-1 = a-1-s by ring,
      Real.rpow_sub ht' (a-1) s, ← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (hb t ht.1)
      (by positivity : 0 ≤ a*t^(a-1))]
  rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl
    (show -1 < a-s-1 by linarith)),sub_add_cancel,Real.one_rpow] at hi
  have hz : |∫ t in (1:ℝ)..x, a*t^(a-1)*f t| ≤ 2*B*x^(a-s) := by
    have hd : a*B ≤ 2*B*(a-s) := by nlinarith
    rw [← mul_div_assoc] at hi
    exact hi.trans ((div_le_iff₀ hp).mpr (by
      linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ x^(a-s) by positivity),
        mul_nonneg ha'.le hc]))
  rw [avg,ite_eq_left hx',abs_div,abs_of_pos (by positivity : 0 < x^a),
    div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  rw [Real.rpow_sub hx',← mul_div_assoc] at hz
  exact (le_div_iff₀ (by positivity : 0 < x^s)).mp hz

lemma cascade_weight_crude (k : ℕ) (ha : 1 ≤ a) (hs : s ≤ 1/2)
    (hf : Regular f) (hc : 0 ≤ B) (hb : Decays s B f) :
    Decays s (3^k*B) (cascade a k f) := by
  induction k generalizing f a B with
  | zero => simpa only [pow_zero,one_mul,cascade]
  | succ k ih =>
    rw [cascade, show (3:ℝ)^(k+1)*B = 3^k*(B+2*B) by ring]
    exact ih (by linarith) (cut_regular _ hf) (by positivity)
      (hb.sub (avg_weighted ha hs hf hc hb))

lemma separated_decay (k : ℕ) (ha : 1 ≤ a) (hs : s ≤ 1/2)
    (hf : Regular f) (hc : 0 ≤ B) (hb : Decays s B f) :
    Decays s ((8/2^(k+1))*B) (cut (2*a*2^k) (avg a f)) := by
  intro x hx
  have hx' : 0 < x := by linarith
  let d : ℝ := 2^(k+1)
  have hd : 2 ≤ d := by
    have h := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)
    unfold d
    rw [pow_succ]
    linarith
  have hd' : 0 < d := by linarith
  have h1 : a < a*d := by nlinarith
  have hn : 0 < a*d-a := by linarith
  have hq : a/(a*d-a) ≤ 2/d := by
    rw [div_le_div_iff₀ hn hd']
    nlinarith
  rw [show 2*a*2^k = a*d by unfold d; ring, cancellation h1 hf, abs_mul,
    abs_of_pos (show 0 < a/(a*d-a) by apply div_pos _ hn; linarith),mul_assoc]
  have hm := (avg_weighted (show 1 ≤ a*d by linarith) hs hf hc hb).sub
    (avg_weighted ha hs hf hc hb) x hx
  refine (mul_le_mul hq hm (by positivity) (by positivity)).trans_eq ?_
  unfold d
  ring

private lemma weighted_aux (k : ℕ) (ha : 1 ≤ a) (hs : s ≤ 1/2)
    (hf : Regular f) (hc : 0 ≤ B) (hb : Decays s B f) :
    Decays s (512*B) (cascade a k f) ∧
    (5 ≤ k → Decays s ((512-8192/2^k)*B) (cascade a k f)) := by
  induction k using Nat.strong_induction_on generalizing a f B with
  | ind k ih =>
    by_cases hk : k ≤ 5
    · have hh := cascade_weight_crude k ha hs hf hc hb
      have ht : (3:ℝ)^k ≤ 3^5 := pow_le_pow_right₀ (by norm_num) hk
      constructor
      · exact fun x hx => (hh x hx).trans (mul_le_mul_of_nonneg_right (by linarith) hc)
      · intro h
        have : k = 5 := by omega
        subst k
        exact fun x hx => (hh x hx).trans (mul_le_mul_of_nonneg_right (by norm_num) hc)
    obtain ⟨r,rfl⟩ : ∃ r : ℕ, k = r+2 := ⟨k-2,by omega⟩
    have ha' : 1 ≤ 2*a := by linarith
    have h1 := (ih (r+1) (by omega) ha' hf hc hb).2 (by omega)
    have h2 := separated_decay r ha hs hf hc hb
    have h3 := (ih r (by omega) ha' (cut_regular _ (avg_regular a hf))
      (by positivity) h2).1
    have h4 : Decays s ((512-8192/2^(r+2))*B) (cascade a (r+2) f) := by
      rw [cascade,show cut a f = f - avg a f from rfl,cascade_sub _ _ hf (avg_regular _ hf),
        cascade_last _ _ (avg_regular a hf)]
      intro x hx
      refine ((h1.sub h3) x hx).trans_eq ?_
      rw [pow_succ _ (r+1)]
      ring
    exact ⟨fun x hx => (h4 x hx).trans (mul_le_mul_of_nonneg_right
      (sub_le_self _ (by positivity)) hc),fun _ => h4⟩

theorem weighted (k : ℕ) (ha : 1 ≤ a) (hs : s ≤ 1/2)
    (hf : Regular f) (hc : 0 ≤ B) (hb : Decays s B f) :
    Decays s (512*B) (cascade a k f) := (weighted_aux k ha hs hf hc hb).1

end
end Quet.Means
