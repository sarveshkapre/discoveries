import Lift2
namespace AtlasPartitions.Higher
open General
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {N : Nat} [NeZero N]
theorem commute (a : Fin N) (s : Sq N) : splitE a (up 2 s) = up 2 (splitS a s) := by
  funext n
  match n with
  | 0 | 1 => simp [splitE,splitS,evenD,addS,sc,shift,up,diff,Fin.mul_zero]
  | n+2 =>
    simp only [splitE,splitS,evenD,addS,sc,shift,up,show (n+2)%2=n%2 by omega,
      show (n+2)/2=n/2+1 by omega,diff]
    split <;> simp [Fin.mul_zero]

abbrev seq (N c : Nat) [NeZero N] := red N (uniform 2 c)

theorem selfRule (c : Nat) : D c (seq N c) = up 2 (seq N c) := by
  conv => lhs; rw [seq,uniform_rule 2 c (by decide),D,diff_geometric]
  funext n; simp only [seq,up,dilate,red]; split <;> rfl

theorem commD (j : Nat) (a : Fin N) (s : Sq N) :
    D j (splitS a s) = splitS a (D j s) := by
  induction j with
  | zero => simp only [D,diff_none]
  | succ j ih =>
    unfold D at *
    rw [diff_step,diff_step,ih,splitS,dlin,dshift,splitS]
theorem invol (a : Fin N) (ha : a+a=0) (hb : a*a=0) :
    ((-1:Fin N)+a)*(-1+a)=1 := by grind
theorem scaledWord (x : Nat) (hx : 0<x) (a : Fin N) (ha : a+a=0) (hb : a*a=0)
    (h : sharpAt N x a) :
    seq N (2*x-1) = splitS a (up 2 (seq N (x-1))) := by
  apply unique_rule (2*x-1)
  · simp [seq,red,uniform,stages_zero,splitS,addS,diff,sc,shift,up,Fin.mul_zero]
  · exact selfRule _
  · rw [Nat.two_mul,link x hx a ha hb h,commute,eup,commD,selfRule]
theorem both (s : Sq N) (a : Fin N) (j : Nat) :
    splitS a (up 2 s) (2*j) = s j ∧
    splitS a (up 2 s) (2*j+1) = (minus N + a)*s j := by
  have q : up 2 s (2*j)=s j := by simpa using up_digit 2 0 j (by decide) s
  constructor
  · cases j with
    | zero => simp [splitS,diff,up,addS,sc,shift,Fin.mul_zero]
    | succ j =>
      rw [show 2*(j+1)=2*j+1+1 by omega] at q ⊢
      simp [splitS,diff,addS,sc,shift,q,up_digit 2 1 j (by decide) s,Fin.mul_zero]
  · simp [splitS,diff,addS,sc,shift,q,up_digit 2 1 j (by decide) s,fm]
theorem doubling (k x : Nat) (hx : 0<x) (hm : 2^(k+1) ∣ x) (i : Nat) :
    2^(k+3) ∣ uniform 2 (2*x-1) i ↔ 2^(k+3) ∣ uniform 2 (x-1) (i/2) := by
  let n := 2^(k+3)
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.pow_pos (by decide))⟩
  have eq : n=2^(k+1)+2^(k+1)+(2^(k+1)+2^(k+1)) := by
    unfold n;rw [Nat.pow_succ,Nat.mul_two,Nat.pow_succ,Nat.mul_two]
  obtain ⟨a,u,v,h⟩ := allMultiples k _ x rfl eq hm
  have z (c j : Nat) : n ∣ uniform 2 c j ↔ seq n c j=0 := by
    simp only [seq,red,Fin.ext_iff,Fin.val_ofNat,Fin.val_zero,Nat.dvd_iff_mod_eq_zero]
  change n ∣ _ ↔ n ∣ _
  rw [z,z,scaledWord x hx a u v h]
  obtain ⟨g,f⟩ := both (seq n (x-1)) a (i/2)
  rcases (show i=2*(i/2) ∨ i=2*(i/2)+1 by omega) with l|l
  · conv => lhs; lhs; arg 3;rw [l]
    rw [g]
  · conv => lhs; lhs; arg 3;rw [l]
    rw [f,negone]
    have e : ((-1 : Fin n)+a)*(-1+a)=1 := invol a u v
    generalize seq n (x-1) (i/2) = t
    constructor
    · intro w; rw [← Fin.one_mul t,← e,Fin.mul_assoc,w,Fin.mul_zero]
    · intro w; rw [w,Fin.mul_zero]
theorem tower (k x j i : Nat) (hx : 0<x) (hm : 2^(k+1) ∣ x) :
    2^(k+3) ∣ uniform 2 (2^j*x-1) i ↔ 2^(k+3) ∣ uniform 2 (x-1) (i/2^j) := by
  induction j generalizing i with
  | zero => simp
  | succ j ih =>
    rw [Nat.pow_succ 2 j, Nat.mul_comm (2^j) 2, Nat.mul_assoc,
        doubling k _ (Nat.mul_pos (Nat.pow_pos (by decide)) hx) (Nat.dvd_mul_left_of_dvd hm _),
        ih,Nat.div_div_eq_div_mul]
#print axioms doubling
#print axioms tower
end AtlasPartitions.Higher
