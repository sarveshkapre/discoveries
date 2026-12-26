import Machine
namespace AtlasPartitions
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
variable {N : Nat} [NeZero N]

open Tag
def evenGap (u : Nat) := ∃ j : Nat, u = 4^j
def oddGap (u : Nat) := ∃ j : Nat, u = 2*4^j
def seedForm (p : Bool) (r : Nat) := r=1 ∨ (p=true ∧ ∃ j : Nat, r=1+4*4^j)
def family (p : Bool) (u : Nat) := ∃ a r : Nat, seedForm p r ∧ u=2^a*r
def Fits (q : Tag) (u : Nat) : Prop :=
  match q with
  | L => u=0 ∨ family true u
  | H => u=0 ∨ family false u
  | B => u=0 ∨ oddGap u
  | A => u=0 ∨ evenGap u
  | E => u=0
  | I => u=1
  | J => u=1 ∨ ∃ j : Nat, u=1+2*4^j
  | Dd => False
theorem fZero (q : Tag) : Fits q 0 ↔ yes q=true := by
  cases q <;> simp [Fits,yes]
  intro; omega
theorem fe (p : Bool) (u : Nat) : family p (2*u) ↔ family p u := by
  constructor
  · rintro ⟨a,r,h,e⟩
    cases a with
    | zero =>
      simp at e
      rcases h with h|⟨_,j,h⟩ <;> omega
    | succ a =>
      rw [Nat.pow_succ,Nat.mul_comm (2^a),Nat.mul_assoc] at e
      exact ⟨a,r,h,by omega⟩
  · rintro ⟨a,r,h,rfl⟩
    exact ⟨a+1,r,h,by rw [Nat.pow_succ]; ac_rfl⟩
theorem fo (p : Bool) (u : Nat) :
    family p (2*u+1) ↔ u=0 ∨ (p=true ∧ oddGap u) := by
  constructor
  · rintro ⟨a,r,h,e⟩
    cases a with
    | zero =>
      simp at e
      rcases h with h|⟨p,j,h⟩
      · exact .inl (by omega)
      · exact .inr ⟨p,j,by omega⟩
    | succ a => rw [Nat.pow_succ,Nat.mul_comm (2^a),Nat.mul_assoc] at e; omega
  · rintro (rfl | ⟨p,j,h⟩)
    · exact ⟨0,1,.inl rfl,rfl⟩
    · exact ⟨0,1+4*4^j,.inr ⟨p,j,rfl⟩,by simp; omega⟩
theorem ee (u : Nat) : evenGap (2*u) ↔ oddGap u := by
  constructor
  · rintro ⟨j,h⟩
    cases j with
    | zero => simp at h; omega
    | succ j => rw [Nat.pow_succ] at h; exact ⟨j,by omega⟩
  · rintro ⟨j,h⟩; exact ⟨j+1,by rw [Nat.pow_succ]; omega⟩
theorem eo (u : Nat) : evenGap (2*u+1) ↔ u=0 := by
  constructor
  · rintro ⟨j,h⟩
    cases j with
    | zero => simp at h; omega
    | succ j => rw [Nat.pow_succ] at h; omega
  · rintro rfl; exact ⟨0,rfl⟩
theorem fStep (q : Tag) (u b : Nat) (hb : b<2) : Fits q (2*u+b) ↔ Fits (go q b) u := by
  have o : ¬ oddGap (2*u+1) := by rintro ⟨j,h⟩; omega
  have i : ¬ ∃ j : Nat, 2*u=1+2*4^j := by rintro ⟨j,h⟩; omega
  have j : (∃ j : Nat, 2*u+1=1+2*4^j) ↔ evenGap u := by
    unfold evenGap; exact exists_congr fun _ => by omega
  have w : oddGap (2*u) ↔ evenGap u := by
    unfold evenGap oddGap; exact exists_congr fun _ => by omega
  have a : 2*u≠1 := by omega
  rcases (show b=0 ∨ b=1 by omega) with rfl|rfl <;> cases q <;>
    simp [Fits,go,fe,fo,ee,eo,o,i,j,w,a,show 2*u=0 ↔ u=0 by omega]
end AtlasPartitions
