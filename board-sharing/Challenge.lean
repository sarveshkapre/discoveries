module

public import Mathlib.Tactic

@[expose] public section

namespace TwoIntersections

open Set

variable {α : Type*}
abbrev Family (α : Type*) := Set α → Prop

/-- Closure under arbitrary finite sequences of free binary gates. -/
inductive Free (F : Family α) : Family α where
  | input {s} : F s → Free F s
  | meet {s t} : Free F s → Free F t → Free F (s ∩ t)

def With (F : Family α) (h : Set α) : Family α := fun t => F t ∨ t = h

def Two (F : Family α) (z : Set α) : Prop :=
  ∃ a b, Free F a ∧ Free F b ∧
    ∃ c d, Free (With F (a ∪ b)) c ∧ Free (With F (a ∪ b)) d ∧
      Free (With (With F (a ∪ b)) (c ∪ d)) z

def Rectangle {ι κ : Type*} (s : Set (ι × κ)) : Prop :=
  ∃ rows : Set ι, ∃ cols : Set κ, s = rows ×ˢ cols

end TwoIntersections

namespace ThreeIntersections

open Set TwoIntersections

variable {α : Type*}

/-- Three paid gates, with arbitrary free gates and fan-out between them. -/
def Three (F : Family α) (z : Set α) : Prop :=
  ∃ a b, Free F a ∧ Free F b ∧ Two (With F (a ∪ b)) z

end ThreeIntersections

namespace ThreeIntersectionsFormula

open Set TwoIntersections

variable {α : Type*}

/-- Formula cost counts occurrences of paid unions, including repeated subtrees. -/
inductive Formula (F : Family α) : ℕ → Set α → Prop where
  | base {z} : F z → Formula F 0 z
  | meet {m n s t} : Formula F m s → Formula F n t → Formula F (m+n) (s ∩ t)
  | join {m n s t} : Formula F m s → Formula F n t → Formula F (m+n+1) (s ∪ t)

end ThreeIntersectionsFormula

namespace SixFormulaCheck

abbrev Code := BitVec 6

def masks : Fin 6 → Code := ![44,22,29,62,32,56]

end SixFormulaCheck

namespace SixSharing

open Set TwoIntersections ThreeIntersectionsFormula
open SixFormulaCheck (masks)

abbrev Cell := Fin 6 × Fin 6

def zero : Set Cell := {p | (masks p.1).getLsbD p.2.val = true}

/-- The displayed six-by-six zero set has circuit cost three and formula cost four, counting unions of previously available sets and treating intersections as free. -/
theorem exact_circuit_formula_gap :
    ThreeIntersections.Three Rectangle zero ∧ ¬ Two Rectangle zero ∧
    Formula Rectangle 4 zero ∧ ∀ n, n < 4 → ¬ Formula Rectangle n zero := by
  sorry

end SixSharing
