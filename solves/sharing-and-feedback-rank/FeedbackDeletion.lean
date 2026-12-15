import OrientationRectangles

namespace OrientationRectangles
namespace Deletion

variable {I : Type*}

def stepOn (D : Diagram I) (A : Set I) (raw : Set (I × Bool)) : Set I →o Set I where
  toFun state := {i | i ∈ A ∧ ∀ b, arm D raw state i b}
  monotone' := fun _ _ h _ hi => ⟨hi.1,(advance D raw).monotone h hi.2⟩

def state (D : Diagram I) (A : Set I) (raw : Set (I × Bool)) : Set I :=
  (stepOn D A raw).lfp

theorem fires_iff (D : Diagram I) (A : Set I) (raw : Set (I × Bool)) (i : I) :
    i ∈ state D A raw ↔ i ∈ A ∧ ∀ b, arm D raw (state D A raw) i b := by
  change i ∈ (stepOn D A raw).lfp ↔ i ∈ stepOn D A raw (stepOn D A raw).lfp
  rw [(stepOn D A raw).map_lfp]

theorem state_mono (D : Diagram I) {A B : Set I} (s : A ⊆ B) (raw : Set (I × Bool)) :
    state D A raw ⊆ state D B raw := by
  apply (stepOn D A raw).lfp_le
  exact fun i h => (fires_iff D B raw i).2 ⟨s h.1,h.2⟩

def reject (D : Diagram I) (A O : Set I) (raw : Set (I × Bool)) : Prop :=
  ∀ i ∈ O, i ∉ state D A raw

def readSet (D : Diagram I) (g : I) (b : Bool) : Set I := {j | D.reads g b j}

theorem reject_union (D : Diagram I) (A O P : Set I) (raw : Set (I × Bool)) :
    reject D A (O ∪ P) raw ↔ reject D A O raw ∧ reject D A P raw := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (Or.inl hi),fun i hi => h i (Or.inr hi)⟩
  · rintro ⟨h,k⟩ i (hi|hi)
    · exact h i hi
    · exact k i hi

/-- A failed selected output may be deleted if one raw arm of that gate is
absent and all predecessors read through that arm are also asked to fail. -/
theorem delete_output (D : Diagram I) (A O : Set I) (g : I) (ha : g ∈ A) (ho : g ∈ O)
    (raw : Set (I × Bool)) :
    reject D A O raw ↔ ∃ b, (g,b) ∉ raw ∧
      reject D (A \ {g}) (O ∪ readSet D g b) raw := by
  classical
  have sub : state D (A \ {g}) raw ⊆ state D A raw :=
    state_mono D (A := A \ {g}) (B := A) (fun _ h => h.1) raw
  constructor
  · intro no
    have h : ¬ ∀ b, arm D raw (state D A raw) g b :=
      fun yes => no g ho ((fires_iff D A raw g).2 ⟨ha,yes⟩)
    obtain ⟨b,fails⟩ := not_forall.mp h
    refine ⟨b,fun hr => fails (Or.inl hr),?_⟩
    rintro j (hj|hj) active
    · exact no j hj (sub active)
    · exact fails (Or.inr ⟨j,sub active,hj⟩)
  · rintro ⟨b,miss,no⟩
    have back : state D A raw ⊆ state D (A \ {g}) raw := by
      apply (stepOn D A raw).lfp_le
      rintro i ⟨hi,all⟩
      by_cases eq : i=g
      · subst i
        rcases all b with hr | ⟨j,hj,read⟩
        · exact (miss hr).elim
        · exact (no j (Or.inr read) hj).elim
      · exact (fires_iff D (A \ {g}) raw i).2 ⟨⟨hi,eq⟩,all⟩
    exact fun i hi yes => no i (Or.inl hi) (back yes)

noncomputable def indicator (p : Prop) : ℤ := by
  classical
  exact if p then 1 else 0

/-- Exact integer recurrence. The three products use different choices of
exponents on g's raw pair, so recursive monomial supports cannot collide. -/
theorem signed_deletion (D : Diagram I) (A O : Set I) (g : I) (ha : g ∈ A) (ho : g ∈ O)
    (raw : Set (I × Bool)) :
    let A' := A \ {g}
    let L := O ∪ readSet D g false
    let R := O ∪ readSet D g true
    let z := fun b => indicator ((g,b) ∉ raw)
    indicator (reject D A O raw) =
      z false * indicator (reject D A' L raw) +
      z true * indicator (reject D A' R raw) -
      z false * z true * indicator (reject D A' (L ∪ R) raw) := by
  classical
  dsimp only
  rw [delete_output D A O g ha ho raw,
      reject_union D (A \ {g}) (O ∪ readSet D g false) (O ∪ readSet D g true) raw]
  rw [Bool.exists_bool]
  by_cases x : (g,false) ∈ raw <;> by_cases y : (g,true) ∈ raw <;>
    by_cases l : reject D (A \ {g}) (O ∪ readSet D g false) raw <;>
    by_cases r : reject D (A \ {g}) (O ∪ readSet D g true) raw <;>
    simp [indicator,x,y,l,r]

#print axioms delete_output
#print axioms signed_deletion
end Deletion
end OrientationRectangles
