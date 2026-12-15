import Std

/- Binary words on the observed edges are represented by their supports.
A frame specifies coordinates and a fundamental word for each coordinate.
For a graphic cycle space these words are fundamental cycles. -/
namespace CyclePivot

abbrev Mask (E : Type) := E → Prop

variable {E : Type}

def diff (a b : Mask E) : Mask E :=
  fun g => (a g ∧ ¬b g) ∨ (b g ∧ ¬a g)

structure Code (E : Type) where
  word : Mask E → Prop
  add : ∀ a b, word a → word b → word (diff a b)

structure Frame (C : Code E) where
  D : Mask E
  F : E → Mask E
  sound : ∀ i, D i → C.word (F i)
  unit : ∀ i, D i → ∀ g, D g → (F i g ↔ g = i)
  spans : ∀ u, C.word u → (∀ g, D g → ¬u g) → ∀ g, ¬u g

def replace (D : Mask E) (i j : E) : Mask E :=
  fun g => (D g ∧ g ≠ i) ∨ g = j

variable {C : Code E} (b : Frame C)

def Frame.path (s : Frame C) (i j : E) : Prop :=
  s.D i ∧ ¬s.D j ∧ s.F i j

open Classical in
noncomputable def row (i j g : E) : Mask E :=
  if g = j then b.F i else
  if b.F g j then diff (b.F g) (b.F i) else b.F g

theorem exchange_independent {i j : E} (hj : b.path i j)
    (u : Mask E) (hu : C.word u) (zero : ∀ g, replace b.D i j g → ¬u g) :
    ∀ g, ¬u g := by
  by_cases hi : u i
  · have w := C.add u (b.F i) hu (b.sound i hj.1)
    have van : ∀ g, b.D g → ¬diff u (b.F i) g := by
      intro g hg
      rw [diff, b.unit i hj.1 g hg]
      by_cases h : g = i
      · subst g
        simp [hi]
      · have := zero g (.inl ⟨hg,h⟩)
        simp [this,h]
    exact False.elim (b.spans _ w van j (.inr ⟨hj.2.2,zero j (.inr rfl)⟩))
  · exact b.spans u hu (fun g hg => by
      by_cases h : g = i
      · exact h.symm ▸ hi
      · exact zero g (.inl ⟨hg,h⟩))

noncomputable def pivot {i j : E} (hj : b.path i j) : Frame C where
  D := replace b.D i j
  F := row b i j
  sound := by
    intro g hg
    rcases hg with ⟨h,_⟩|rfl
    · have ne : g ≠ j := by rintro rfl; exact hj.2.1 h
      unfold row
      rw [ite_eq_right ne]
      split
      · exact C.add _ _ (b.sound _ h) (b.sound _ hj.1)
      · exact b.sound _ h
    · simpa [row] using b.sound i hj.1
  unit := by
    intro g hg k hk
    rcases hg with ⟨dg,gi⟩|eq
    · have gj : g ≠ j := by rintro rfl; exact hj.2.1 dg
      unfold row
      rw [ite_eq_right gj]
      rcases hk with ⟨dk,ki⟩|rfl
      · have n : ¬b.F i k := fun h => ki ((b.unit i hj.1 k dk).mp h)
        split <;> simp [diff,n,b.unit g dg k dk]
      · split <;> simp_all only [diff,hj.2.2,ne_eq,Ne.symm gj,not_true_eq_false,
          and_false,or_self]
    · subst g
      simp only [row,ite_true]
      rcases hk with ⟨dk,ki⟩|rfl
      · have ne : k ≠ j := by rintro rfl; exact hj.2.1 dk
        simp [b.unit i hj.1 k dk,ki,ne]
      · exact iff_of_true hj.2.2 rfl
  spans := exchange_independent b hj

theorem reverse_path {i j : E} (hj : b.path i j) :
    (pivot b hj).path j i := by
  refine ⟨.inr rfl,?_,?_⟩
  · rintro (⟨_,h⟩|h)
    · exact h rfl
    · exact hj.2.1 (h ▸ hj.1)
  · change row b i j j i
    simp [row,b.unit i hj.1 i hj.1]

theorem other_path {i j k : E} (hj : b.path i j) (dk : b.D k)
    (ki : k ≠ i) :
    (b.path k j ∧ (pivot b hj).path k i) ∨
    (∀ x, b.path k x → (pivot b hj).path k x) := by
  have kj : k ≠ j := by rintro rfl; exact hj.2.1 dk
  have dk' : (pivot b hj).D k := .inl ⟨dk,ki⟩
  by_cases h : b.F k j
  · refine .inl ⟨⟨dk,hj.2.1,h⟩,dk',(reverse_path b hj).2.1,?_⟩
    change row b i j k i
    simp [row,kj,h,diff,b.unit k dk i hj.1,Ne.symm ki,b.unit i hj.1 i hj.1]
  · refine .inr ?_
    intro x hx
    refine ⟨dk',?_,?_⟩
    · rintro (⟨d,_⟩|rfl)
      · exact hx.2.1 d
      · exact h hx.2.2
    · change row b i j k x
      simpa [row,kj,h] using hx.2.2

#print axioms exchange_independent
#print axioms pivot
#print axioms reverse_path
#print axioms other_path
end CyclePivot
