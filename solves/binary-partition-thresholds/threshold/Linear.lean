import Decision
namespace AtlasPartitions.General
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
variable {N : Nat} [NeZero N]

variable {m h : Nat}

theorem monoBudget (N i j : Nat) (p : i≤j) : budget N i ≤ budget N j := by
  induction j generalizing i with
  | zero => have : i=0 := by omega
            subst i; exact Nat.le_refl _
  | succ j ih =>
    cases i with
    | zero => rw [budget,budget]; omega
    | succ i => rw [budget,budget]; exact Nat.add_le_add_left (Nat.mul_le_mul_left N (ih i (by omega))) 1

def multiplier (k : Nat) := 2^(budget (2^(k+1)) (2^(k+1)+1)+1)

theorem linear (k c : Nat) (r : Fin (2^(k+1))) (n : Nat)
    (x : uniform 2 c n % 2^(k+1) = r.val) :
    ∃ j < multiplier k * (c/2^k+1), uniform 2 c j % 2^(k+1) = r.val := by
  obtain ⟨p,e⟩ := parameters k c
  let u := c/2^k+1
  let h := 2^k-c%2^k
  have lift (i : Nat) :
      valAt (2^k) h u [1] i = r ↔ uniform 2 c i % 2^(k+1) = r.val := by
    have a (s : Sq (2^(k+1))) : filt [1] s = s := diff_none s
    simp only [valAt,start p _ _ e,a,red,Fin.ext_iff,Fin.val_ofNat,h,u]
  obtain ⟨j,w⟩ := earliest (f:=fun i => valAt (2^k) h u [1] i=r) n ((lift n).mpr x)
  refine ⟨j,?_,(lift j).mp w.1⟩
  have small := window p r u j [1] (by simp) w (u.log2+1) Nat.lt_log2_self
  have l := p.le
  have g := p.size
  have mono := monoBudget (2^(k+1)) (h+2^k+1) (2^(k+1)+1) (by unfold h; omega)
  have z := Nat.pow_le_pow_right (Nat.zero_lt_two) (Nat.add_le_add_right mono (u.log2+1))
  apply Nat.lt_of_lt_of_le small
  apply Nat.le_trans z
  rw [show budget (2^(k+1)) (2^(k+1)+1)+(u.log2+1) =
    budget (2^(k+1)) (2^(k+1)+1)+1+u.log2 by omega,Nat.pow_add]
  exact Nat.mul_le_mul_left (multiplier k) (Nat.log2_self_le (n:=u) (Nat.succ_ne_zero _))

theorem cutoff (k c : Nat) :
    (∃ n, 2^(k+1) ∣ uniform 2 c n) ↔
    ∃ j < multiplier k * (c/2^k+1), 2^(k+1) ∣ uniform 2 c j := by
  constructor
  · rintro ⟨n,x⟩
    obtain ⟨j,l,w⟩ := linear k c 0 n (Nat.dvd_iff_mod_eq_zero.mp x)
    exact ⟨j,l,Nat.dvd_iff_mod_eq_zero.mpr w⟩
  · rintro ⟨j,_,w⟩; exact ⟨j,w⟩

def readPair (m h : Nat) : Nat → Nat → Nat → Poly N → Fin N
  | 0,_,_,P => P.headD 0
  | i+1,u,n,P => readPair m h i (u/2) (n/2) (child m h (u%2) (n%2) P)

theorem pairSpec (p : Precision N m h) (i u n : Nat) (P : Poly N) (a : n<2^i) :
    readPair m h i u n P = valAt m h u P n := by
  induction i generalizing n u P with
  | zero =>
    have : n=0 := by simpa using a
    rw [this,readPair,valAt,headVal]
  | succ i ih =>
    rw [Nat.pow_succ] at a
    rw [readPair,ih _ _ _ (by omega),valAt,← step p _ _ _ _ _ (by omega),
        Nat.div_add_mod,Nat.div_add_mod]

def residue (k c n : Nat) : Fin (2^(k+1)) :=
  readPair (2^k) (2^k-c%2^k) (n.log2+1) (c/2^k+1) n [1]

theorem residueSpec (k c n : Nat) :
    (residue k c n).val = uniform 2 c n % 2^(k+1) := by
  obtain ⟨p,e⟩ := parameters k c
  have a (s : Sq (2^(k+1))) : filt [1] s = s := diff_none s
  rw [residue,pairSpec p _ _ _ _ Nat.lt_log2_self,valAt,start p _ _ e,a]
  rfl
#print axioms cutoff
#print axioms linear
#print axioms residueSpec
end AtlasPartitions.General
