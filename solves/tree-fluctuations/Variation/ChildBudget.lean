import Variation.AnyChild

/-!
# Paying for a search through the children

Suppose that below n the failure probability at order i is bounded
by C / i^p. Searching all child trees preserves that power, with a
constant depending on p, if the other tree is at least half as large.
-/

noncomputable section
namespace Variation

def lowBudget (p n : ℕ) (z C : ℝ) :=
  ∀ j, 0 < j → j < n → (j:ℝ)^p * loss z j j ≤ C

variable {n m k i u p : ℕ} {z C a : ℝ}

theorem shrink (h : (i:ℝ)^p * a ≤ C) (ha : 0 ≤ a)
    (b : n ≤ k*i) : (n:ℝ)^p * a ≤ k^p * C := by
  have c := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ))
    (by exact_mod_cast b : (n:ℝ) ≤ (k:ℝ)*i) p
  rw [mul_pow] at c
  exact (mul_le_mul_of_nonneg_right c ha).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left h (by positivity)))

theorem lowBudget.bound (e : lowBudget p n z C) (hi : 0 < i) (h : i < n)
    (a : m ≤ k*i) (b : m ≤ k*u) (hu : 0 < u) :
    (m:ℝ)^p * loss z i u ≤ k^p * C := by
  have c := lt_min hi hu
  have d := e (min i u) c ((min_le_left _ _).trans_lt h)
  have v : m ≤ k * min i u := by
    rcases le_total i u with w | w
    · rwa [min_eq_left w]
    rwa [min_eq_right w]
  exact (mul_le_mul_of_nonneg_left (loss_mono c (min_le_left _ _) (min_le_right _ _) z)
    (by positivity : 0 ≤ (m:ℝ)^p)).trans (shrink d (loss_nonneg _ _ _) v)

def childRatio (p : ℕ) := 8*2^p
def childFee (p : ℕ) : ℝ := 4*((childRatio p:ℝ)^p)

theorem childRatio_ge (p : ℕ) : 2 ≤ childRatio p := by
  unfold childRatio
  have h := Nat.one_le_pow p 2 (by decide)
  omega

theorem childFee_ge (p : ℕ) : 1 ≤ childFee p := by
  have w : (1:ℝ) ≤ childRatio p := by exact_mod_cast (show 1 ≤ childRatio p by
    have := childRatio_ge p
    omega)
  unfold childFee
  linarith only [one_le_pow₀ w (n := p)]

private theorem settle {d : ℝ} {s : ℕ} (hm : 0 < m) (hc : 1 ≤ C)
    (hs : s*childRatio p ≤ m)
    (h : m*d ≤ 2*(s*((2:ℝ)^p*(childFee p*C)/m^p) +
      m*((childRatio p:ℝ)^p*C/m^p))) :
    (m:ℝ)^p*d ≤ childFee p*C := by
  have u : (s:ℝ)*(8*2^p) ≤ m := by exact_mod_cast hs
  have a : 0 ≤ childFee p * C :=
    mul_nonneg (zero_le_one.trans (childFee_ge p)) (zero_le_one.trans hc)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (m:ℝ))
  have w := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (m:ℝ)^p)
  have r := mul_le_mul_of_nonneg_right u a
  have y := mul_nonneg (by positivity : (0:ℝ) ≤ m) a
  have f := congrArg (fun v => (m:ℝ)*(v*C)) (show childFee p = 4*((childRatio p:ℝ)^p) from rfl)
  field_simp at w
  linarith only [w,r,y,f]

theorem dry_bound (e : lowBudget p n z C) (hc : 1 ≤ C)
    (hm : 0 < m) (h : m ≤ n) (hu : m ≤ 2*u) :
    (m:ℝ)^p * dry z m u ≤ childFee p * C := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have pu : 0 < u := by omega
    have pos := zero_lt_one.trans_le hc
    by_cases q : m = 1
    · subst m
      simp only [Nat.cast_one,one_pow,one_mul]
      exact (dry_le _ hm pu).trans (one_le_mul_of_one_le_of_one_le (childFee_ge _) hc)
    have f : 0 < childFee p := zero_lt_one.trans_le (childFee_ge p)
    let D := childRatio p
    have gd : 2 ≤ D := childRatio_ge _
    let s := m / D
    have l : s * D ≤ m := Nat.div_mul_le_self _ _
    have r : m < (s+1)*D := by
      rw [Nat.mul_comm]
      exact Nat.lt_mul_div_succ m (show 0 < D by omega)
    refine settle hm hc l (dry_recur (s := s) (by omega) z (by positivity) (by positivity)
      (fun i hi ri w => ?_) (fun i v ri => ?_))
    · rw [le_div_iff₀ (by positivity),mul_comm]
      have w₂ : 2*i ≤ m := (Nat.mul_le_mul gd w).trans (by rw [Nat.mul_comm]; exact l)
      exact shrink (k := 2) (ih (m-i) (by omega) (by omega) (by omega) (by omega))
        (dry_nonneg _ _ _) (by omega)
    rw [le_div_iff₀ (by positivity),mul_comm]
    apply e.bound (Nat.zero_le s |>.trans_lt v) (ri.trans_le h) _ _ pu
    · rw [Nat.mul_comm]
      exact r.le.trans (Nat.mul_le_mul_right _ v)
    exact hu.trans (Nat.mul_le_mul_right u gd)

end Variation
