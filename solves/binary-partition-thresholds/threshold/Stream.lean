import Lift
namespace AtlasPartitions.General
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
variable {N : Nat} [NeZero N]

structure Precision (N m h : Nat) : Prop where
  le : h ≤ m
  pos : 0 < m
  power : ∃ k, m = 2^k
  size : N=m+m

variable {m h : Nat}
theorem rise (p : Precision N m h) (s : Sq N) :
    D (m+m) (up 2 s) = up 2 (D m s) := by
  obtain ⟨k,rfl⟩ := p.power
  exact liftAll k p.size s

theorem many (p : Precision N m h) (u : Nat) (s : Sq N) :
    D (m*u+m*u) (up 2 s) = up 2 (D (m*u) s) := by
  induction u with
  | zero => simp only [D,Nat.mul_zero,Nat.add_zero,diff_none]
  | succ u ih =>
    rw [Nat.mul_succ, show m*u+m+(m*u+m) = m+m+(m*u+m*u) by omega,dadd,ih]
    rw [Nat.add_comm (m*u) m,dadd m (m*u),rise p]

theorem seedRule (p : Precision N m h) :
    state N 2 (m-h) m = D h (up 2 (state N 2 (m-h) m)) := by
  apply diff_unique (m+(m-h))
  change D _ _ = D _ _
  have le := p.le
  rw [← dadd,show m+(m-h)+h=m+m by omega,rise p,state]
  conv => rhs; rw [D,diff_geometric]
  conv => lhs; rw [uniform_rule 2 (m-h) (by decide),← geom_add,D,diff_geometric]
  funext n
  simp only [up,dilate,red]
  split <;> rfl

theorem start (p : Precision N m h) (u c : Nat) (eq : c+h=m*u) :
    Z N m h u = red N (uniform 2 c) := by
  apply unique_rule c
  · rw [zeroZ]; simp [red,uniform,stages_zero]; rfl
  · unfold Z
    conv => lhs; rw [seedRule p]
    rw [← dadd, ← dadd, show c+m*u+h=m*u+m*u by omega,many p]
  · conv => lhs; rw [uniform_rule 2 c (by decide),D,diff_geometric]
    funext n
    simp only [up,dilate,red]
    split <;> rfl

theorem step (p : Precision N m h) (u b d n : Nat) (P : Poly N) (hd : d<2) :
    filt P (Z N m h (2*u+b)) (2*n+d) =
    filt (child m h b d P) (Z N m h u) n := by
  have w : Z N m h (2*u+b) = D (h+m*b) (up 2 (Z N m h u)) := by
    unfold Z
    conv => lhs; rw [seedRule p]
    rw [← dadd,Nat.mul_add,Nat.mul_left_comm m 2 u,Nat.two_mul,
        show m*u+m*u+m*b+h=h+m*b+(m*u+m*u) by omega,dadd,many p]
  rw [w,D,← filt_mul,digit_step 2 d n hd]
  rfl

omit [NeZero N] in
theorem plen (P Q : Poly N) : (plus P Q).length = max P.length Q.length := by
  induction P generalizing Q with
  | nil => simp [plus]
  | cons a P ih => cases Q <;> simp [plus,ih] <;> omega

theorem dlen (i : Nat) : (diffs N i).length ≤ i+1 := by
  induction i with
  | zero => simp [diffs]
  | succ i ih =>
    rw [diffs,mul,plen,List.length_map,List.length_cons,mul,plen,List.length_map]
    simp only [List.length_cons,mul,List.length_nil]
    omega

omit [NeZero N] in
theorem picklen (P : Poly N) (d : Nat) (hd : d<2) :
    2*(pick 2 d P).length + d ≤ P.length+1 := by
  induction P generalizing d with
  | nil => simp [pick]; omega
  | cons a P ih =>
    cases d with
    | zero =>
      rw [pick,List.length_cons,List.length_cons]
      have := ih (2-1) (by decide)
      omega
    | succ d =>
      rw [pick,List.length_cons]
      have := ih d (by omega)
      omega

theorem productLen (P : Poly N) (j : Nat) :
    (mul P (diffs N j)).length ≤ P.length+j := by
  have t := dlen (N:=N) j
  induction P with
  | nil => simp [mul]
  | cons a P ih =>
    rw [mul,plen,List.length_map,List.length_cons,List.length_cons]
    omega

theorem bounded (_p : Precision N m h) (b d : Nat) (hb : b<2) (hd : d<2)
    (P : Poly N) (hp : P.length ≤ h+m+1) : (child m h b d P).length ≤ h+m+1 := by
  have a := productLen P (h+m*b)
  have f : m*b ≤ m := by simpa using Nat.mul_le_mul_left m (show b≤1 by omega)
  have q := picklen (mul P (diffs N (h+m*b))) d hd
  unfold child
  omega
end AtlasPartitions.General
