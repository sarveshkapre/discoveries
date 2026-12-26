import Sharp
namespace AtlasPartitions.Higher
open General
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {N : Nat} [NeZero N]
local infixl:65 " ⊞ " => addS
local infixr:70 " ⋄ " => sc

def splitS (a : Fin N) (s : Sq N) := diff s ⊞ a ⋄ shift s
def splitE (a : Fin N) (s : Sq N) := evenD s ⊞ a ⋄ shift (shift s)
def sharpAt (N x : Nat) [NeZero N] (a : Fin N) :=
  ∀ s : Sq N, D (x+x) s = E x s ⊞ a ⋄ shift (E (x-1) s)

theorem topBit (k m : Nat) (em : m=2^(k+1)) (en : N=m+m+(m+m)) :
    sharpAt N m (Fin.ofNat N (m+m)) := by
  intro s
  subst m
  obtain ⟨t,w⟩ := strong k s
  rw [w]
  have a : Fin.ofNat N (2^(k+1)+2^(k+1))+Fin.ofNat N (2^(k+1)+2^(k+1))=0 := by
    rw [← red_add,← en];apply Fin.ext;simp
  funext i
  simp only [sc,addS]
  grind

theorem plain (k m : Nat) (em : m=2^k) (en : N=m+m) : sharpAt N m 0 := by
  intro s
  subst m
  obtain ⟨t,w⟩ := expand k s
  rw [w,← en]
  funext i; simp [addS,sc,Fin.zero_mul]
theorem extra (m x : Nat) (hm : 0<m) (a : Fin N) (h : sharpAt N m a)
    (g : sharpAt N x 0) : sharpAt N (m+x) a := by
  intro s
  have eq : D (x+x) s = E x s := by
    rw [g s];funext n;simp [addS,sc,Fin.zero_mul]
  rw [show m+x+(m+x)=m+m+(x+x) by omega, dadd,eq,h (E x s),
    ← eadd,← eadd,show m-1+x=m+x-1 by omega]

theorem allMultiples (k m x : Nat) (em : m=2^(k+1)) (en : N=m+m+(m+m))
    (hx : m∣x) : ∃ a : Fin N, a+a=0 ∧ a*a=0 ∧ sharpAt N x a := by
  have mp : m>0 := by rw [em]; exact Nat.pow_pos (by decide)
  have t := topBit k m em en
  have v := plain (N:=N) (k+2) (m+m) (by rw [Nat.pow_succ,Nat.mul_two,em]) en
  have g : Fin.ofNat N (m+m)+Fin.ofNat N (m+m)=0 := by
    rw [← red_add,← en];apply Fin.ext;simp
  have g' : Fin.ofNat N (m+m)*Fin.ofNat N (m+m)=0 := by
    have h : Fin.ofNat N (m+m)=Fin.ofNat N m+Fin.ofNat N m := red_add _ _
    grind
  obtain ⟨y,rfl⟩ := hx
  induction y using Nat.strongRecOn with
  | ind y ih =>
   match y with
   | 0 =>
    refine ⟨0,by grind,by grind,?_⟩
    intro s; simp only [Nat.mul_zero,Nat.add_zero,D,diff_none,E]
    funext n;simp [addS,sc,Fin.zero_mul]
   | 1 => rw [Nat.mul_one];exact ⟨_,g,g',t⟩
   | y+2 =>
    obtain ⟨a,p,q,u⟩ := ih y (by omega)
    by_cases hy : y=0
    · subst y;rw [Nat.mul_two]; exact ⟨0,by grind,by grind,v⟩
    · rw [Nat.mul_add,Nat.mul_two]
      exact ⟨a,p,q,extra _ _ (Nat.mul_pos mp (by omega)) _ u v⟩

theorem basic (a : Fin N) (ha : a+a=0) (hb : a*a=0) (s : Sq N) :
    evenD (splitS a s) ⊞ a ⋄ shift (splitS a s) = diff (splitE a s) := by
  funext n
  match n with
  | 0 | 1 | 2 | n+3 =>
    simp only [splitS,splitE,evenD,addS,sc,shift,diff,negone] <;> grind

theorem link (x : Nat) (hx : 0<x) (a : Fin N) (ha : a+a=0) (hb : a*a=0)
    (h : sharpAt N x a) (s : Sq N) :
    D (x+x-1) (splitS a s) = E (x-1) (splitE a s) := by
  apply diff_inj
  change diff (filt _ _) = _
  rw [← diff_step,show x+x-1+1=x+x by omega]
  change D (x+x) _ = _
  rw [h _,de,← basic a ha hb, evenLin,evenShift]
  have z (t : Sq N) : E (x-1) (evenD t) = E x t := by
    change E _ (E 1 t) = _
    rw [← eadd,show x-1+1=x by omega]
  rw [z]
end AtlasPartitions.Higher
