import Proof
namespace AtlasPartitions.Higher
open Pat
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
def old (x : Nat) :=
    (∃ a : Nat, x=2*2^a) ∨ x=12 ∨ (∃ j : Nat, x=2*(16*4^j+1)) ∨
    (∃ a j : Nat, x=8*(2^a*(4*4^j+1))) ∨ x=138
def six (x : Nat) :=
    x=24 ∨ x=48 ∨ x=522 ∨ (∃ j : Nat, x=2*(16*(4^j*17)+1)) ∨
    (∃ a : Nat, x=16*(2^a*21)) ∨ (∃ a : Nat, x=16*(2^a*81))
def seven (x : Nat) :=
    x=96 ∨ (∃ a j : Nat, x=32*(2^a*(64*(4^j*5)+1)))

theorem cons (x : Nat) (p : Pat) (l : Language) :
    Matches (p::l) x ↔ matchesP p x ∨ Matches l x := by
  simp [Matches,or_and_right,exists_or]
theorem nil (x : Nat) : Matches [] x ↔ False := by simp [Matches]
theorem append (x : Nat) (l t : Language) :
    Matches (l++t) x ↔ Matches l x ∨ Matches t x := by
  simp [Matches,or_and_right,exists_or]

theorem unnest (f : Nat → Nat) (P : Nat → Prop) :
    (∃ t, (∃ j, t = f j) ∧ P t) ↔ ∃ j, P (f j) := by
  constructor
  · rintro ⟨_,⟨j,rfl⟩,a⟩;exact ⟨j,a⟩
  · rintro ⟨j,a⟩;exact ⟨_,⟨j,rfl⟩,a⟩
theorem unnest2 (f : Nat → Nat → Nat) (P : Nat → Prop) :
    (∃ t, (∃ j k, t = f j k) ∧ P t) ↔ ∃ j k, P (f j k) := by
  constructor
  · rintro ⟨_,⟨j,k,rfl⟩,a⟩;exact ⟨j,k,a⟩
  · rintro ⟨j,k,a⟩;exact ⟨_,⟨j,k,rfl⟩,a⟩
theorem oldRule (x : Nat) (hx : x>0) : Matches rules64 x ↔ old x := by
  simp only [rules64,cons,nil,or_false,matchesP]
  simp [old,show x≠0 by omega,Nat.pow_mul,unnest,unnest2,← Nat.mul_assoc]
theorem sixRule (x : Nat) (hx : x>0) : Matches rules128 x ↔ old x ∨ six x := by
  rw [rules128,append,oldRule x hx]
  apply or_congr_right
  simp only [cons,nil,or_false,matchesP]
  simp [six,Nat.pow_mul,unnest,← Nat.mul_assoc]
theorem sevenRule (x : Nat) (hx : x>0) : Matches rules256 x ↔ (old x ∨ six x) ∨ seven x := by
  rw [rules256,append,sixRule x hx]
  apply or_congr_right
  simp only [cons,nil,or_false,matchesP]
  simp [seven,Nat.pow_mul,unnest,unnest2,← Nat.mul_assoc]
theorem rule128 (c : Nat) : misses 128 c ↔ old (c+1) ∨ six (c+1) :=
  (classify128 c).trans (sixRule _ (by omega))
theorem rule256 (c : Nat) : misses 256 c ↔ (old (c+1) ∨ six (c+1)) ∨ seven (c+1) :=
  (classify256 c).trans (sevenRule _ (by omega))
#print axioms rule128
#print axioms rule256
end AtlasPartitions.Higher
