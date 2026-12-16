import CrownBudget

/-! Translate actual changes in the occupied index sets and used colors
    into the three budget transitions. The colors in R are the ones Alice
    has chosen to protect on the opposite side. -/
namespace CrownTransitions
open CrownBudget
variable {n k : ℕ}

abbrev Indices (n : ℕ) := Finset (Fin n)
abbrev Palette (k : ℕ) := Finset (Fin k)

def counts (S W : Indices n) (C R : Palette k) : Count :=
  ⟨C.card,(W \ S).card,R.card⟩

theorem start {D : ℕ} {S W : Indices n} {C : Palette k}
    (distinct : C.card ≤ S.card) (size : S.card + W.card ≤ D) :
    bounded D (counts S W C ∅) := by
  have le := Finset.card_le_card (show W \ S ⊆ W from Finset.sdiff_subset)
  simp only [bounded,counts,Finset.card_empty]
  omega

theorem passive {S S' W W' : Indices n} {C R : Palette k}
    (same : S ⊆ S') (noNew : ∀ i ∈ W', i ∈ W ∨ i ∈ S') :
    Round (counts S W C R) (counts S' W' C R) := by
  refine Round.routine le_rfl ?_ le_rfl
  apply Finset.card_le_card
  intro i hi
  obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hi
  exact Finset.mem_sdiff.mpr ⟨(noNew i h).resolve_right h',fun he => h' (same he)⟩

theorem answer_weak (S W : Indices n) (C R : Palette k) (i : Fin n) :
    Round (counts S W C R) (counts (insert i S) (insert i W) C R) := by
  apply passive (Finset.subset_insert _ _)
  intro j hj
  rcases Finset.mem_insert.mp hj with h|h
  · subst j; exact Or.inr (Finset.mem_insert_self _ _)
  · exact Or.inl h

theorem charge_pending (S W : Indices n) (C R : Palette k) {i : Fin n}
    (unplayed : i ∉ S) (opposite : i ∈ W) (z : Fin k) :
    Round (counts S W C R) (counts (insert i S) W (insert z C) R) := by
  refine Round.closes (Finset.card_insert_le _ _) ?_ le_rfl
  have hi : i ∈ W \ S := Finset.mem_sdiff.mpr ⟨opposite,unplayed⟩
  have eq : W \ (insert i S) = (W \ S).erase i := by
    ext j
    simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_erase]
    tauto
  change (W \ (insert i S)).card + 1 ≤ (W \ S).card
  rw [eq]
  exact le_of_eq (Finset.card_erase_add_one hi)

theorem charge_color (S W : Indices n) (C R : Palette k)
    (i : Fin n) (z u : Fin k) (newColor : u ∉ R) :
    Round (counts S W C R) (counts (insert i S) (insert i W) (insert z C) (insert u R)) := by
  refine Round.earns (Finset.card_insert_le _ _) ?_ ?_
  · apply Finset.card_le_card
    intro j h
    simp only [Finset.mem_sdiff,Finset.mem_insert] at h ⊢
    tauto
  · change R.card + 1 ≤ (insert u R).card
    rw [Finset.card_insert_of_notMem newColor]

#print axioms start
#print axioms passive
#print axioms answer_weak
#print axioms charge_pending
#print axioms charge_color
end CrownTransitions
