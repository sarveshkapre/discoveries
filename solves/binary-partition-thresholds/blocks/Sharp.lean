import Stream
namespace AtlasPartitions.Higher
open General
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {N : Nat} [NeZero N]
local infixl:65 " ⊞ " => addS
local infixr:70 " ⋄ " => sc
theorem negone : minus N = -(1 : Fin N) := by
  have := cancel (1 : Fin N)
  rw [Fin.mul_one] at this
  grind
theorem evenLin (j : Nat) (x y : Sq N) (a : Fin N) :
    E j (x ⊞ a ⋄ y) = E j x ⊞ a ⋄ E j y := by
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
theorem evenShift (j : Nat) (x : Sq N) : E j (shift x) = shift (E j x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [E,ih,E]
    funext n
    cases n <;> simp [evenD,addS,sc,shift,Fin.mul_zero]
theorem base4 (s : Sq N) : D 4 s =
    E 2 s ⊞ (Fin.ofNat N 4) ⋄ (shift (E 1 s) ⊞ (2:Fin N) ⋄
       (shift (shift s) ⊞ minus N ⋄ shift s)) := by
  have w : Fin.ofNat N 4 = (4:Fin N) := rfl
  have r (i : Nat) (t : Sq N) : D (i+1) t = diff (D i t) := diff_step _ _
  have a (t : Sq N) : D 0 t=t := diff_none _
  rw [show 4=Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))) by rfl,r,r,r,r,a,w]
  funext n
  match n with
  | 0 | 1 | 2 | 3 | n+4 =>
     simp only [show 2=Nat.succ 1 by rfl,show 1=Nat.succ 0 by rfl,E,evenD,addS,sc,shift,diff,negone]
     <;> grind
theorem strong (k : Nat) (s : Sq N) :
    let m := 2^(k+1)
    ∃ t, D (m+m) s = E m s ⊞ (Fin.ofNat N (m+m)) ⋄
      (shift (E (m-1) s) ⊞ (2:Fin N) ⋄ t) := by
  induction k generalizing s with
  | zero => exact ⟨_,base4 s⟩
  | succ k ih =>
    let m := 2^(k+1)
    let a := Fin.ofNat N (m+m)
    obtain ⟨t,w⟩ := ih s
    let T := shift (E (m-1) s) ⊞ (2:Fin N) ⋄ t
    obtain ⟨u,v⟩ := ih T
    let U := shift (E (m-1) T) ⊞ (2:Fin N) ⋄ u
    let z := Fin.ofNat N (2^k)
    refine ⟨E m t ⊞ z ⋄ U,?_⟩
    have h : a = z+z+(z+z) := by unfold a m z; rw [Nat.pow_succ,Nat.mul_two,red_add,red_add]
    have y : E m T = shift (E (m+m-1) s) ⊞ (2:Fin N) ⋄ E m t := by
      have pos : 0<m := Nat.pow_pos (by decide)
      unfold T; rw [evenLin,evenShift,← eadd,show m+(m-1)=m+m-1 by omega]
    change D (m+m) s = E m s ⊞ a ⋄ T at w
    change D (m+m) T = E m T ⊞ a ⋄ U at v
    rw [show 2^(k+1+1)=m+m by rw [Nat.pow_succ,Nat.mul_two]]
    change D (m+m+(m+m)) s = E (m+m) s ⊞ Fin.ofNat N (m+m+(m+m)) ⋄
      (shift (E (m+m-1) s) ⊞ (2:Fin N) ⋄ (E m t ⊞ z ⋄ U))
    rw [dadd,w,lin,ed,w,v,evenLin,y,eadd m m,red_add (m+m)]
    funext n
    simp only [addS,sc,show Fin.ofNat N (m+m)=a by rfl,h]
    grind
end AtlasPartitions.Higher
