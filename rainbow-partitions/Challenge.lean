module

public import Mathlib.Data.List.Range
public import Mathlib.Data.Set.BooleanAlgebra

@[expose] public section

/-! For a family of minimal representatives of distinct colours satisfying complement symmetry and the three-block rule, each nested pair gives a charge on its difference. Each disjoint pair gives a charge on the complement of its union in one orientation. Charges on equal or complementary sets coincide, including their orientation. -/

namespace RainbowCharge

open Set
variable {α β : Type} {f : Set α → β} {R : Set (Set α)}

/-- Complement symmetry, the three-block colour rule and minimal representatives of distinct colours. -/
structure Rules (f : Set α → β) (R : Set (Set α)) : Prop where
  mirror : ∀ X, f Xᶜ = f X
  triple : ∀ X Y, X.Nonempty → Y.Nonempty → Disjoint X Y → X ∪ Y ≠ univ →
    f X = f Y ∨ f (X ∪ Y) = f X ∨ f (X ∪ Y) = f Y
  proper : ∀ X ∈ R, X.Nonempty ∧ X ≠ univ
  distinct : InjOn f R
  minimal : ∀ X ∈ R, ∀ A : Set α, A.Nonempty → A ⊂ X → f A ≠ f X

/-- A disjoint set carries the first representative’s colour and their union has the second colour. -/
structure Charge (f : Set α → β) (R : Set (Set α)) (A B C : Set α) : Prop where
  left : A ∈ R
  right : B ∈ R
  separated : Disjoint A C
  first : f C = f A
  second : f (A ∪ C) = f B

theorem nested (r : Rules f R) {A B} (a : A ∈ R) (b : B ∈ R) (ab : A ⊂ B) :
    Charge f R A B (B \ A) := by
  sorry

theorem apart (r : Rules f R) {A B} (a : A ∈ R) (b : B ∈ R)
    (ab : A ≠ B) (dj : Disjoint A B) :
    Charge f R A B (A ∪ B)ᶜ ∨ Charge f R B A (A ∪ B)ᶜ := by
  sorry

theorem unique (r : Rules f R) {A B C A' B' C'}
    (p : Charge f R A B C) (q : Charge f R A' B' C')
    (same : C = C' ∨ C = C'ᶜ) : A = A' ∧ B = B' ∧ C = C' := by
  sorry

end RainbowCharge
