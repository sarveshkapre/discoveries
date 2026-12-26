module

public import Coordinates

@[expose] public section

namespace WellMixingCounts

open Mixing

/-- Injectivity on the four coordinate lines also controls the inverse lines. -/
theorem wellMixing_iff {n : ℕ} (T : Equiv.Perm (Square n)) :
    WellMixing T ↔ Latin (fun i j => (T (i, j)).1) ∧
      Latin (fun i j => (T (i, j)).2) := by
  constructor
  · exact fun h => ⟨h.1, h.2.1⟩
  rintro ⟨ha, hb⟩
  have unique_preimage (u v : Square n)
      (hu : u.1 = v.1 ∨ u.2 = v.2)
      (hv : (T u).1 = (T v).1 ∨ (T u).2 = (T v).2) : u = v := by
    obtain ⟨i,j⟩ := u
    obtain ⟨k,l⟩ := v
    rcases hu with h | h
    · change i = k at h
      subst k
      rcases hv with h | h
      · exact Prod.ext rfl (ha.1 i j l h)
      · exact Prod.ext rfl (hb.1 i j l h)
    · change j = l at h
      subst l
      rcases hv with h | h
      · exact Prod.ext (ha.2 j i k h) rfl
      · exact Prod.ext (hb.2 j i k h) rfl
  have inverse (a b : Square n)
      (h : (T.symm a).1 = (T.symm b).1 ∨ (T.symm a).2 = (T.symm b).2)
      (k : a.1 = b.1 ∨ a.2 = b.2) : a = b :=
    T.symm.injective (unique_preimage _ _ h (by simpa using k))
  exact ⟨ha,hb,⟨fun x y z h => congrArg Prod.snd (inverse (x,y) (x,z) (.inl h) (.inl rfl)),
                fun x y z h => congrArg Prod.fst (inverse (y,x) (z,x) (.inl h) (.inr rfl))⟩,
               ⟨fun x y z h => congrArg Prod.snd (inverse (x,y) (x,z) (.inr h) (.inl rfl)),
                fun x y z h => congrArg Prod.fst (inverse (y,x) (z,x) (.inr h) (.inr rfl))⟩⟩

def swapIf {X : Type*} (b : Bool) (x : X × X) : X × X :=
  if b then (x.2, x.1) else x

/-- Two pairs of orthogonal Latin squares permit independent symbol relabelings,
    simultaneous transposition, and an exchange of the squares. -/
def trisotopicPairs {X : Type*} (S T : X × X → X × X) : Prop :=
  ∃ (row col first second : Equiv.Perm X) (transpose exchange : Bool),
    ∀ i j, S (i,j) =
      let ij := swapIf transpose (i,j)
      let ab := T (row ij.1, col ij.2)
      swapIf exchange (first ab.1, second ab.2)

theorem isotopic_iff {n : ℕ} (S T : Equiv.Perm (Square n)) :
    Isotopic S T ↔ trisotopicPairs S T := by
  constructor
  · rintro ⟨a,b,c,d,σ,τ,hσ,hτ,rfl⟩
    rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
    · exact ⟨c,d,a,b,false,false,fun _ _ => rfl⟩
    · exact ⟨c,d,a,b,false,true,fun _ _ => rfl⟩
    · exact ⟨c,d,a,b,true,false,fun _ _ => rfl⟩
    · exact ⟨c,d,a,b,true,true,fun _ _ => rfl⟩
  · rintro ⟨c,d,a,b,t,s,h⟩
    let swap : Bool → Equiv.Perm (Square n) :=
      fun bit => if bit then Equiv.prodComm _ _ else Equiv.refl _
    have valid (bit : Bool) : swap bit = Equiv.refl _ ∨ swap bit = Equiv.prodComm _ _ := by
      cases bit <;> simp [swap]
    refine ⟨a,b,c,d,swap t,swap s,valid t,valid s,?_⟩
    ext x : 1
    obtain ⟨i,j⟩ := x
    cases t <;> cases s <;> exact h i j

end WellMixingCounts

#print axioms WellMixingCounts.wellMixing_iff
#print axioms WellMixingCounts.isotopic_iff
