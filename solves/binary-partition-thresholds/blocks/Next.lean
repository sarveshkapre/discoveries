import Closed
import Eval9
namespace AtlasPartitions.Higher
open Pat
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
def extras6 : Language := rules128.drop rules64.length
def extras7 : Language := rules256.drop rules128.length
def extras8 : Language := rules512.drop rules256.length
def eight (x : Nat) :=
    x=36 ∨ x=132 ∨ x=516 ∨ x=2064 ∨ x=4128 ∨ x=26 ∨ x=56 ∨ x=88 ∨
    x=112 ∨ x=180 ∨ x=232 ∨
    (∃ j : Nat, x=2*(128*4^j+1)) ∨
    (∃ j : Nat, x=2*(32*(4^j*3)+1)) ∨
    (∃ j : Nat, x=4*(2*(256*4^j+1)+1)) ∨
    (∃ a : Nat, x=16*(2^a*13)) ∨
    (∃ j : Nat, x=2*(16*(4^j*273)+1))

theorem extra6 (x : Nat) : Matches extras6 x ↔ six x := by
  simp only [extras6,rules128,List.drop_left,cons,nil,or_false,matchesP]
  simp [six,Nat.pow_mul,unnest,← Nat.mul_assoc]
theorem extra7 (x : Nat) : Matches extras7 x ↔ seven x := by
  simp only [extras7,rules256,List.drop_left,cons,nil,or_false,matchesP]
  simp [seven,Nat.pow_mul,unnest,unnest2,← Nat.mul_assoc]
theorem extra8 (x : Nat) : Matches extras8 x ↔ eight x := by
  simp only [extras8,rules512,List.drop_left,cons,nil,or_false,matchesP]
  simp [eight,Nat.pow_mul,unnest,← Nat.mul_assoc]

theorem classify512 (c : Nat) : misses 512 c ↔ Matches rules512 (c+1) := by
  have a := checked512
  unfold pass512 at a
  exact rule (Q:=q512) (L:=rules512) (m:=256) (d:=8) ⟨by decide,by decide,⟨8,rfl⟩,rfl⟩
    (by decide) (by decide) a (by decide) c

theorem rule512 (c : Nat) :
    misses 512 c ↔ ((old (c+1) ∨ six (c+1)) ∨ seven (c+1)) ∨ eight (c+1) := by
  rw [classify512,show rules512=rules256++extras8 by rfl,append,extra8,sevenRule _ (by omega)]
#print axioms rule512
end AtlasPartitions.Higher
