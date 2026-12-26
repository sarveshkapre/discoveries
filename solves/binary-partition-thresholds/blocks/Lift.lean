import Machine
namespace AtlasPartitions.General
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
variable {N : Nat} [NeZero N]

def shift (s : Sq N) : Sq N
  | 0 => 0
  | n+1 => s n

def addS (s t : Sq N) : Sq N := fun i => s i + t i
def sc (a : Fin N) (s : Sq N) : Sq N := fun i => a * s i
local infixl:65 " ⊞ " => addS
local infixr:70 " ⋄ " => sc

theorem dlin (s t : Sq N) (a : Fin N) :
    diff (s ⊞ a ⋄ t) = diff s ⊞ a ⋄ diff t := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    simp only [diff,addS,sc,mf]
    rw [middle,← Fin.mul_assoc (minus N) a,Fin.mul_comm (minus N) a,Fin.mul_assoc]

theorem dshift (s : Sq N) : diff (shift s) = shift (diff s) := by
  funext i
  match i with
  | 0 => rfl
  | 1 => simp [shift,diff,Fin.mul_zero]
  | i+2 => rfl

def evenD (s : Sq N) := s ⊞ (minus N) ⋄ shift (shift s)
def E : Nat → Sq N → Sq N
  | 0, s => s
  | i+1, s => evenD (E i s)

theorem de (j : Nat) (s : Sq N) : diff (E j s) = E j (diff s) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [E,E,evenD,dlin,dshift,dshift,ih]; rfl

theorem ed (i j : Nat) (s : Sq N) : D i (E j s) = E j (D i s) := by
  induction i with
  | zero => simp only [D,diff_none]
  | succ i ih => unfold D at *; rw [diff_step,diff_step,ih,de]

theorem eadd (i j : Nat) (s : Sq N) : E (i+j) s = E i (E j s) := by
  induction i with
  | zero => simp [E]
  | succ i ih => rw [Nat.succ_add,E,E,ih]

theorem eup (m : Nat) (s : Sq N) : E m (up 2 s) = up 2 (D m s) := by
  induction m with
  | zero => rw [D,diff_none]; rfl
  | succ m ih =>
    rw [E,ih]; unfold D; rw [diff_step]
    generalize filt (diffs N m) s = t
    funext n
    match n with
    | 0 => simp [evenD,addS,sc,shift,up,diff,Fin.mul_zero]
    | 1 => simp [evenD,addS,sc,shift,up,Fin.mul_zero]
    | n+2 =>
      simp only [evenD,addS,sc,shift,up,show (n+2)%2=n%2 by omega,
        show (n+2)/2=n/2+1 by omega,diff]
      split <;> simp [Fin.mul_zero]

theorem lin (i : Nat) (s t : Sq N) (a : Fin N) :
    D i (s ⊞ a ⋄ t) = D i s ⊞ a ⋄ D i t := by
  induction i with
  | zero => simp only [D,diff_none]
  | succ i ih => unfold D at *; rw [diff_step,ih,dlin,diff_step,diff_step]

theorem doubleD (s : Sq N) : D 2 s = E 1 s ⊞ (Fin.ofNat N 2) ⋄ ((minus N) ⋄ shift (diff s)) := by
  have two : Fin.ofNat N 2 = (1:Fin N)+1 := red_add 1 1
  rw [D,diff_step,diff_step,diff_none,E,E,evenD,two]
  funext n
  match n with
  | 0 => simp [addS,sc,shift,diff,Fin.mul_zero]
  | 1 => simp [addS,sc,shift,diff,fm,Fin.one_mul,Fin.mul_zero,fa]
  | n+2 =>
    simp only [addS,sc,diff,shift,fm,Fin.one_mul]
    rw [fa,fa,← fa (minus N * s n), mf (minus N) (s (n+1)), 
      ← fa (minus N * s n),fc (minus N * s n),fa (minus N * s (n+1)),cancel,Fin.add_zero]

theorem expand (k : Nat) (s : Sq N) :
    ∃ t, D (2^k+2^k) s = E (2^k) s ⊞ (Fin.ofNat N (2^k+2^k)) ⋄ t := by
  induction k generalizing s with
  | zero => exact ⟨_,doubleD s⟩
  | succ k ih =>
    let m := 2^k
    obtain ⟨t,w⟩ := ih s
    obtain ⟨z,v⟩ := ih t
    refine ⟨E m t ⊞ (Fin.ofNat N m) ⋄ z,?_⟩
    rw [Nat.pow_succ,Nat.mul_two,dadd,eadd,w,lin,ed,w,v]
    have el (j : Nat) (x y : Sq N) (a : Fin N) : E j (x ⊞ a ⋄ y) = E j x ⊞ a ⋄ E j y := by
      induction j with
      | zero => rfl
      | succ j hj =>
        rw [E,hj,E,E]
        funext n
        match n with
        | 0 | 1 => simp [evenD,addS,sc,shift,Fin.mul_zero]
        | n+2 =>
          simp only [evenD,addS,sc,shift,mf]
          rw [middle,← Fin.mul_assoc (minus N) a,Fin.mul_comm (minus N) a,Fin.mul_assoc]
    rw [el, red_add (2^k+2^k)]
    funext n
    simp only [addS,sc,fm,mf,fa]
    rw [red_add]
    simp only [fm,mf,fa]
    simp only [← Fin.mul_assoc]
    ac_rfl

theorem liftAll (k : Nat) (hn : N=2^k+2^k) (s : Sq N) :
    D (2^k+2^k) (up 2 s) = up 2 (D (2^k) s) := by
  obtain ⟨t,w⟩ := expand k (up 2 s)
  rw [w,eup,← hn]
  funext i
  simp [addS,sc,Fin.zero_mul]
end AtlasPartitions.General
