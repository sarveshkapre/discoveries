module
-- Lean module port of https://github.com/sarveshkapre/discoveries/blob/09637739d44317d8a3f5797ea71a13477390cbf6/solves/orthogonal-array-count/A130145Arrays.lean

public import A130145Count

@[expose] public section

namespace A130145

abbrev Runs (n : ℕ) := Fin (8 * n + 4)
abbrev Column := Fin 4
abbrev BinaryArray (n : ℕ) := Runs n → Column → Bool

/-- Strength two with each ordered pair of levels occurring 2n+1 times. -/
def IsOrthogonal {n : ℕ} (a : BinaryArray n) : Prop :=
  ∀ c d : Column, c ≠ d → ∀ x y : Bool,
    (Finset.univ.filter (fun r : Runs n => a r c = x ∧ a r d = y)).card = 2 * n + 1

abbrev OrthogonalArray (n : ℕ) := {a : BinaryArray n // IsOrthogonal a}

/-- The equivalence used by Stufken–Tang. Levels are permuted independently
after choosing a column permutation. -/
def ArrayIso {n : ℕ} (a b : OrthogonalArray n) : Prop :=
  ∃ (r : Equiv.Perm (Runs n)) (c : Equiv.Perm Column) (s : Column → Equiv.Perm Bool),
    ∀ i j, b.1 i j = s j (a.1 (r i) (c j))

theorem arrayIso_refl {n : ℕ} (a : OrthogonalArray n) : ArrayIso a a :=
  ⟨Equiv.refl _, Equiv.refl _, fun _ => Equiv.refl _, fun _ _ => rfl⟩

theorem arrayIso_symm {n : ℕ} {a b : OrthogonalArray n} (h : ArrayIso a b) :
    ArrayIso b a := by
  obtain ⟨r, c, s, h⟩ := h
  refine ⟨r.symm, c.symm, (fun j => (s (c.symm j)).symm), fun i j => ?_⟩
  rw [h, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

theorem arrayIso_trans {n : ℕ} {a b c : OrthogonalArray n}
    (hab : ArrayIso a b) (hbc : ArrayIso b c) : ArrayIso a c := by
  obtain ⟨r₁, c₁, s₁, h₁⟩ := hab
  obtain ⟨r₂, c₂, s₂, h₂⟩ := hbc
  exact ⟨r₂.trans r₁, c₂.trans c₁, (fun j => (s₁ (c₂ j)).trans (s₂ j)),
    fun i j => (h₂ i j).trans (congrArg (s₂ j) (h₁ (r₂ i) (c₂ j)))⟩

def arraySetoid (n : ℕ) : Setoid (OrthogonalArray n) where
  r := ArrayIso
  iseqv := ⟨arrayIso_refl, arrayIso_symm, arrayIso_trans⟩

abbrev ArrayClass (n : ℕ) := Quotient (arraySetoid n)

open scoped BigOperators in
/-- The shifted index displays the OEIS offset directly. The typed premise
is the mathematical classification from Theorem 1, expressed in marked
magnitudes. Deriving this premise directly in Lean is a separate task. -/
theorem arrays_count_from_classification (n : ℕ)
    (classification : ArrayClass (n + 1) ≃
      {o : MarkedMagnitudes // o.ordered ∧ o.weight = (n : ℤ)}) :
    Nat.card (ArrayClass (n + 1)) =
      ∑ j : Fin (n + 1), Nat.card {p : ColoredParts // p.weight = j.val} := by
  rw [Nat.card_congr (classification.trans (markedEquiv n).symm)]
  exact coloredPartitionSum n

#print axioms arrays_count_from_classification

end A130145
