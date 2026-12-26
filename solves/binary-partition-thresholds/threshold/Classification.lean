import Sound
namespace AtlasPartitions
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
variable {N : Nat} [NeZero N]

def One (x : Nat) : Prop := ∃ a : Nat, x=2^a
-- Additional two-bit cases, with the gap parametrized by even powers.
def Listed (x : Nat) : Prop :=
  One x ∨ x=12 ∨ (∃ j : Nat, x=2*(1+16*4^j)) ∨
    ∃ a j : Nat, x=2^(a+3)*(1+4*4^j)

theorem power16 (c a : Nat) (hc : c>0) (e : c+1=2^a) : avoids 16 c := by
  match a with
  | 0 => simp at e; omega
  | 1 => exact (criteria 8 7 c 1 mod16 (by decide) (by decide) (by omega)).mpr (by exact (rfl : (1:Nat)=1))
  | 2 => exact (criteria 8 5 c 1 mod16 (by decide) (by decide) (by omega)).mpr (by exact (rfl : (1:Nat)=1))
  | k+3 =>
    rw [Nat.pow_add] at e
    apply (criteria 8 1 c (2^k) mod16 (by decide) (by decide) (by omega)).mpr
    exact Or.inr ⟨k,1,.inl rfl,(Nat.mul_one _).symm⟩

theorem classify16 (c : Nat) (hc : 0<c) : avoids 16 c ↔ One (c+1) := by
  constructor
  · intro av
    let u := c/8+1
    let h := 8-c%8
    have e : c+h=8*u := by unfold u h; omega
    have p := (criteria _ h c u mod16 (by unfold h; omega) (by unfold h; omega) e).mp av
    have hu : 0<u := by unfold u; omega
    have hs : h=1 ∨ h=5 ∨ h=7 := by
      have t : h≤8 := by unfold h; omega
      match h with
      | 1 | 5 | 7 => omega
      | 0 | 2 | 3 | 4 | 6 | 8 => exact False.elim p
      | _+9 => omega
    rcases hs with a|a|a <;> rw [a] at p e
    · change u=0 ∨ family false u at p
      rcases p with p|⟨k,r,hr,w⟩
      · omega
      · have z : r=1 := by simpa [seedForm] using hr
        rw [z,Nat.mul_one] at w
        exact ⟨k+3,by rw [Nat.pow_add]; omega⟩
    · change u=1 at p; exact ⟨2,by omega⟩
    · change u=1 at p; exact ⟨1,by omega⟩
  · rintro ⟨a,e⟩
    exact power16 c a hc e

theorem forward32 (c u h : Nat) (e : c+h=16*u) (hu : 0<u) (hh : h≤16)
    (p : Fits (initT 16 h) u) : Listed (c+1) := by
  have hs : h=1 ∨ h=5 ∨ h=9 ∨ h=13 ∨ h=15 := by
    match h with
    | 1 | 5 | 9 | 13 | 15 => omega
    | 0 | 2 | 3 | 4 | 6 | 7 | 8 | 10 | 11 | 12 | 14 | 16 => exact False.elim p
    | _+17 => omega
  rcases hs with a|a|a|a|a <;> subst h
  · change u=0 ∨ family true u at p
    rcases p with p|⟨k,r,(rfl|⟨_,j,rfl⟩),w⟩
    · omega
    · simp at w; exact .inl ⟨k+4,by rw [Nat.pow_add]; omega⟩
    · refine .inr (.inr (.inr ⟨k+1,j,?_⟩))
      rw [show k+1+3=k+4 by omega, Nat.pow_add, Nat.mul_comm (2^k),Nat.mul_assoc]
      omega
  · change u=1 at p; exact .inr (.inl (by omega))
  · change u=1 ∨ ∃ j : Nat, u=1+2*4^j at p
    rcases p with p|⟨j,p⟩
    · exact .inl ⟨3,by omega⟩
    · exact .inr (.inr (.inr ⟨0,j,by simp; omega⟩))
  · change u=1 at p; exact .inl ⟨2,by omega⟩
  · change u=1 ∨ ∃ j : Nat, u=1+2*4^j at p
    rcases p with p|⟨j,p⟩
    · exact .inl ⟨1,by omega⟩
    · exact .inr (.inr (.inl ⟨j,by omega⟩))

theorem classify32 (c : Nat) (hc : 0<c) : avoids 32 c ↔ Listed (c+1) := by
  constructor
  · intro av
    have e : c+(16-c%16)=16*(c/16+1) := by omega
    exact forward32 _ _ _ e (by omega) (by omega)
      ((criteria _ _ _ _ mod32 (by omega) (by omega) e).mp av)
  · rintro (p|e|⟨j,e⟩|⟨a,j,e⟩)
    · exact fun n hn => (classify16 c hc).mpr p n (Nat.dvd_trans (by decide : 16 ∣ 32) hn)
    · exact (criteria 16 5 c 1 mod32 (by decide) (by decide) (by omega)).mpr (by exact (rfl : (1:Nat)=1))
    · exact (criteria 16 15 c (1+2*4^j) mod32 (by decide) (by decide) (by omega)).mpr (.inr ⟨j,rfl⟩)
    · cases a with
      | zero =>
        simp only [Nat.zero_add,show 2^3=8 by decide] at e
        exact (criteria 16 9 c (1+2*4^j) mod32 (by decide) (by decide) (by omega)).mpr (.inr ⟨j,rfl⟩)
      | succ a =>
        rw [show a.succ+3=a+4 by omega,Nat.pow_add,Nat.mul_comm (2^a),Nat.mul_assoc] at e
        exact (criteria 16 1 c (2^a*(1+4*4^j)) mod32 (by decide) (by decide) (by omega)).mpr
          (.inr ⟨a,_,.inr ⟨rfl,j,rfl⟩,rfl⟩)
#print axioms classify32
end AtlasPartitions
