import Base
namespace AtlasPartitions
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
variable {N : Nat} [NeZero N]

abbrev D (i : Nat) (s : Sq N) := filt (diffs N i) s

theorem dadd (i j : Nat) (s : Sq N) : D (i+j) s = D i (D j s) := by
  induction i with
  | zero => simp only [D,Nat.zero_add,diff_none]
  | succ i ih => unfold D at *; rw [Nat.succ_add,diff_step,ih,diff_step]

def liftOK (N : Nat) [NeZero N] (m : Nat) := numeratorOK 2 m m (diffs N 0)
theorem liftMany (m u : Nat) (ok : liftOK N m = true) (s : Sq N) :
    D (m*u+m*u) (up 2 s) = up 2 (D (m*u) s) := by
  induction u with
  | zero => simp only [D,Nat.mul_zero,Nat.add_zero,diff_none]
  | succ u ih =>
    rw [Nat.mul_succ, show m*u+m+(m*u+m) = m+m+(m*u+m*u) by omega,dadd,ih]
    rw [Nat.add_comm (m*u) m,dadd m (m*u)]
    have t := quotient_eq 2 m m _ (by decide) ok (D (m*u) s)
    rw [diff_none] at t
    exact t

theorem unique_rule (c : Nat) (s t : Sq N) (e : s 0 = t 0)
    (a : D c s = up 2 s) (b : D c t = up 2 t) : s=t := by
  have aux (k n : Nat) (x y : Sq N) (h : ∀ i ≤ n, D k x i = D k y i) :
      ∀ i ≤ n, x i = y i := by
    induction k with
    | zero => simpa only [D,diff_none] using h
    | succ k ih =>
      apply ih
      intro i le
      induction i with
      | zero => simpa only [D,diff_step,diff] using h 0 le
      | succ i hi =>
        have w := h (i+1) le
        simp only [D,diff_step,diff] at w
        rw [show filt (diffs N k) x i = filt (diffs N k) y i from hi (by omega)] at w
        have t' := congrArg (fun z => z + filt (diffs N k) y i) w
        simpa only [fa,fc (minus N * _) (filt _ _ _),cancel,Fin.add_zero] using t'
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    apply aux c n s t _ n (by omega)
    intro i le
    rw [a,b]
    by_cases z : i=0
    · simp [up,z,e]
    · simp [up,ih (i/2) (by omega)]

def Z (N : Nat) [NeZero N] (m h u : Nat) := D (m*u) (state N 2 (m-h) m)
def basis (N : Nat) [NeZero N] (m h : Nat) :=
  liftOK N m && numeratorOK 2 (m-h) m (diffs N h)

theorem startEq (m h u c : Nat) (ok : basis N m h = true) (eq : c+h=m*u) :
    Z N m h u = red N (uniform 2 c) := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
  apply unique_rule c
  · have g (i : Nat) (s : Sq N) : D i s 0 = s 0 := by
      induction i with
      | zero => rw [D,diff_none]
      | succ i ih => rw [D,diff_step,diff]; exact ih
    rw [Z,g,state]
    simp [red,geom_zero,uniform,stages_zero]
  · unfold Z
    conv => lhs; rw [state_rule 2 (m-h) m _ (by decide) r]
    change D c (D (m*u) (D h _)) = _
    rw [← dadd, ← dadd, show c+m*u+h=m*u+m*u by omega,liftMany _ _ l]
  · conv => lhs; rw [uniform_rule 2 c (by decide),D,diff_geometric]
    funext n
    simp only [up,dilate,red]
    split <;> rfl

theorem splitZ (m h u b : Nat) (ok : basis N m h = true) :
    Z N m h (2*u+b) = D (h+m*b) (up 2 (Z N m h u)) := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
  unfold Z
  conv => lhs; rw [state_rule 2 (m-h) m _ (by decide) r]
  change D _ (D h _) = _
  rw [← dadd,Nat.mul_add,Nat.mul_left_comm m 2 u,Nat.two_mul,
      show m*u+m*u+m*b+h=h+m*b+(m*u+m*u) by omega,dadd,liftMany _ _ l]

theorem zeroZ (m h u : Nat) : Z N m h u 0 = 1 := by
  have g (i : Nat) (s : Sq N) : D i s 0 = s 0 := by
    induction i with
    | zero => rw [D,diff_none]
    | succ i ih => rw [D,diff_step,diff]; exact ih
  rw [Z,g,state]
  simp [red,geom_zero,uniform,stages_zero]
  <;> rfl
end AtlasPartitions
