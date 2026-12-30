module

public import QuetMeans

@[expose] public section

/-!
# Uniform norm of iterated differences of dyadic power means

The important point is that the bound below does not grow with the
number of factors. Commuting the highest order past all intermediate
ones lets it cancel the lowest-order mean at cost O(2⁻ᵏ).
-/

namespace Quet.Means
open Real Filter Topology Set
noncomputable section

variable {f g : ℝ → ℝ} {a b x B : ℝ}

def cascade : ℝ → ℕ → (ℝ → ℝ) → ℝ → ℝ
  | _, 0, f => f
  | a, k+1, f => cascade (2*a) k (cut a f)

lemma cascade_regular (a : ℝ) (k : ℕ) (hf : Regular f) : Regular (cascade a k f) := by
  induction k generalizing f a with
  | zero => rwa [cascade]
  | succ k ih => rw [cascade]; exact ih _ (cut_regular a hf)

lemma cascade_add (a : ℝ) (k : ℕ) (hf : Regular f) (hg : Regular g) :
    cascade a k (f+g) = cascade a k f + cascade a k g := by
  induction k generalizing f g a with
  | zero => simp only [cascade]
  | succ k ih =>
    rw [cascade, cut_add a hf hg, ih _ (cut_regular a hf) (cut_regular a hg), cascade, cascade]

lemma cascade_sub (a : ℝ) (k : ℕ) (hf : Regular f) (hg : Regular g) :
    cascade a k (f-g) = cascade a k f - cascade a k g := by
  induction k generalizing f g a with
  | zero => simp only [cascade]
  | succ k ih =>
    rw [cascade, cut_sub a hf hg, ih _ (cut_regular a hf) (cut_regular a hg), cascade, cascade]

lemma cascade_pull (a : ℝ) (k : ℕ) (hf : Regular f) :
    cascade a k (pull f) = pull (cascade (2*a) k f) := by
  induction k generalizing f a with
  | zero => simp only [cascade]
  | succ k ih =>
    rw [cascade,cut_pull a hf,ih _ (cut_regular _ hf),cascade]

/-- The highest order can be applied first. -/
lemma cascade_last (a : ℝ) (k : ℕ) (hf : Regular f) :
    cascade a (k+1) f = cascade a k (cut (a*2^k) f) := by
  induction k generalizing f a with
  | zero => simp only [cascade,pow_zero,mul_one]
  | succ k ih =>
    rw [cascade,ih _ (cut_regular _ hf),cascade,
      show a*2^(k+1) = (2*a)*2^k by ring,cut_comm _ a hf]

lemma cascade_crude (ha : 0 < a) (k : ℕ) (hf : Regular f) (hx : 1 ≤ x)
    (hc : 0 ≤ B) (hb : ∀ t ∈ Icc 1 x, |f t| ≤ B) :
    |cascade a k f x| ≤ 2^k*B := by
  induction k generalizing f a B with
  | zero => rw [cascade,pow_zero,one_mul]; exact hb x ⟨hx,le_rfl⟩
  | succ k ih =>
    have hm : ∀ t ∈ Icc 1 x, |cut a f t| ≤ 2*B := by
      intro t ht
      have hM := avg_bound ha hf ht.1 hc (fun y hy => hb y ⟨hy.1,hy.2.trans ht.2⟩)
      rw [cut, two_mul]
      exact (abs_sub _ _).trans (add_le_add (hb t ht) hM)
    rw [cascade,pow_succ,mul_assoc]
    exact ih (by positivity) (cut_regular a hf) (by positivity) hm

lemma separated_bound (ha : 0 < a) (k : ℕ) (hf : Regular f) (hx : 1 ≤ x)
    (hc : 0 ≤ B) (hb : ∀ t ∈ Icc 1 x, |f t| ≤ B) :
    |cut (2*a*2^k) (avg a f) x| ≤ (4/2^(k+1))*B := by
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
    abs_of_pos (show 0 < a/(a*d-a) by positivity)]
  have h2 := (abs_sub (avg (a*d) f x) (avg a f x)).trans (add_le_add
    (avg_bound (by positivity) hf hx hc hb) (avg_bound ha hf hx hc hb))
  refine (mul_le_mul hq h2 (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold d
  ring

private lemma uniform_aux (k : ℕ) (ha : 0 < a) (hf : Regular f) (hx : 1 ≤ x)
    (hc : 0 ≤ B) (hb : ∀ t ∈ Icc 1 x, |f t| ≤ B) :
    |cascade a k f x| ≤ 64*B ∧
    (4 ≤ k → |cascade a k f x| ≤ (64 - 512/2^k)*B) := by
  induction k using Nat.strong_induction_on generalizing a f B with
  | ind k ih =>
    by_cases hs : k ≤ 4
    · have hh := cascade_crude ha k hf hx hc hb
      have ht : (2:ℝ)^k ≤ 2^4 := pow_le_pow_right₀ (by norm_num) hs
      constructor
      · exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) hc)
      · intro h
        have : k = 4 := by omega
        subst k
        exact hh.trans (mul_le_mul_of_nonneg_right (by norm_num) hc)
    obtain ⟨r,rfl⟩ : ∃ r : ℕ, k = r+2 := ⟨k-2,by omega⟩
    have h1 := (ih (r+1) (by omega) (by positivity : 0 < 2*a) hf hc hb).2 (by omega)
    have h2 : ∀ t ∈ Icc 1 x, |cut (2*a*2^r) (avg a f) t| ≤ (4/2^(r+1))*B :=
      fun t ht => separated_bound ha r hf ht.1 hc (fun y hy => hb y ⟨hy.1,hy.2.trans ht.2⟩)
    have h3 := (ih r (by omega) (by positivity : 0 < 2*a)
      (cut_regular _ (avg_regular a hf)) (by positivity) h2).1
    have h4 : |cascade a (r+2) f x| ≤ (64 - 512/2^(r+2))*B := by
      rw [cascade,show cut a f = f - avg a f from rfl,cascade_sub _ _ hf (avg_regular _ hf),
        Pi.sub_apply,cascade_last _ _ (avg_regular a hf)]
      refine (abs_sub _ _).trans ((add_le_add h1 h3).trans_eq ?_)
      rw [pow_succ _ (r+1)]
      ring
    exact ⟨h4.trans (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hc),
      fun _ => h4⟩

/-- The number of factors does not enter the norm bound. -/
theorem uniform (k : ℕ) (ha : 0 < a) (hf : Regular f) (hx : 1 ≤ x)
    (hc : 0 ≤ B) (hb : ∀ t ∈ Icc 1 x, |f t| ≤ B) :
    |cascade a k f x| ≤ 64*B :=
  (uniform_aux k ha hf hx hc hb).1

/-- Number of square-root scales, with a harmless floor at small arguments. -/
def levels (x : ℝ) : ℝ := 1 + max 0 (log (log x))

lemma half_log_two : 1/2 ≤ log (2:ℝ) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (2:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at h
  linarith

lemma log_big (hx : 16 ≤ x) : 2 ≤ log x := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^4)
    (by linarith : (2:ℝ)^4 ≤ x)
  rw [Real.log_pow] at h
  push_cast at h
  linarith [half_log_two]

lemma scale_drop (hx : 16 ≤ x) : levels (√x) + 1/2 ≤ levels x := by
  have hl := log_big hx
  have hl' : 1 ≤ log x / 2 := by linarith
  rw [levels,levels,Real.log_sqrt (by linarith),max_eq_right (Real.log_nonneg hl'),
    max_eq_right (Real.log_nonneg (by linarith : 1 ≤ log x)),
    Real.log_div (by linarith) (by norm_num)]
  linarith [half_log_two]

/-- A square-root recurrence with bounded forcing accumulates at most one
constant per scale, despite the apparent factor two in the triangle inequality. -/
theorem loglog_bound (hf : Regular f) (hc : 0 ≤ B)
    (hg : ∀ x : ℝ, 1 ≤ x → |f x + cut 2 f (√x)| ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → |f x| ≤ C * levels x := by
  obtain ⟨A,hA⟩ := (isCompact_Icc (a := (1:ℝ)) (b := 16)).exists_bound_of_continuousOn
    (hf.mono (fun _ ht => zero_lt_one.trans_le ht.1))
  let C : ℝ := 64*|A| + 128*B + 1
  have hp : 0 < C := by unfold C; positivity
  have hlarge : 128*B ≤ C := by unfold C; linarith [abs_nonneg A]
  have hsmall : 64*|A| ≤ C := by unfold C; linarith
  have hstep (k : ℕ) (x : ℝ) (hx : 1 ≤ x) :
      |cascade 2 k f x + cascade 2 (k+1) f (√x)| ≤ 64*B := by
    have h := uniform k (by norm_num : (0:ℝ) < 2)
      (hf.add (pull_regular (cut_regular 2 hf))) hx hc (fun t ht => hg t ht.1)
    rw [cascade_add _ _ hf (pull_regular (cut_regular 2 hf)),
      cascade_pull _ _ (cut_regular 2 hf), Pi.add_apply, pull] at h
    rw [cascade]
    exact h
  have all (m : ℕ) : ∀ x : ℝ, 1 ≤ x → x ≤ m → ∀ k, |cascade 2 k f x| ≤ C * levels x := by
    induction m with
    | zero => intro x hx h; norm_num at h; linarith
    | succ m ih =>
      intro x hx hxm k
      by_cases h : x ≤ 16
      · have hupper : ∀ t ∈ Icc 1 x, |f t| ≤ |A| := by
          intro t ht
          rw [← Real.norm_eq_abs]
          exact (hA t ⟨ht.1,ht.2.trans h⟩).trans (le_abs_self _)
        have hw : 1 ≤ levels x := le_add_of_nonneg_right (le_max_left _ _)
        exact (uniform k (by norm_num) hf hx (abs_nonneg A) hupper).trans
          (hsmall.trans (le_mul_of_one_le_right hp.le hw))
      · push_cast at hxm
        have hu : √x ≤ m := by
          have hv := Real.sq_sqrt (show 0 ≤ x by linarith)
          nlinarith [Real.sqrt_nonneg x, Nat.cast_nonneg (α := ℝ) m]
        have hi := ih _ (Real.one_le_sqrt.mpr hx) hu (k+1)
        have hw := mul_le_mul_of_nonneg_left (scale_drop (le_of_not_ge h)) hp.le
        have hb := hstep k x hx
        rw [abs_le] at hi hb ⊢
        constructor <;> linarith only [hi,hb,hlarge,hw]
  refine ⟨C,hp,?_⟩
  intro x hx
  obtain ⟨m,hm⟩ := exists_nat_gt x
  simpa only [cascade] using all m x hx hm.le 0

end
end Quet.Means
