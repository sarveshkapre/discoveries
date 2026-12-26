module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fin.Embedding

@[expose] public section

namespace ForbiddenPatterns

/-- A finite signed graph pattern with distinct positive and negative requirements. -/
structure Pattern where
  order : ℕ
  present : SimpleGraph (Fin order)
  absent : SimpleGraph (Fin order)
  consistent : ∀ ⦃x y⦄, present.Adj x y → ¬ absent.Adj x y

/-- A realization is an injective map respecting all required edges and nonedges. -/
def Realizes {V : Type*} (G : SimpleGraph V) (p : Pattern) : Prop :=
  ∃ e : Fin p.order ↪ V,
    (∀ ⦃x y⦄, p.present.Adj x y → G.Adj (e x) (e y)) ∧
    (∀ ⦃x y⦄, p.absent.Adj x y → ¬ G.Adj (e x) (e y))

/-- The host avoids each forbidden pattern. -/
def Free {V : Type*} (G : SimpleGraph V) (P : Set Pattern) : Prop :=
  ∀ ⦃p⦄, p ∈ P → ¬ Realizes G p

/-- The systems have the same avoidance class on all small host types, including infinite ones. -/
def Equivalent (P Q : Set Pattern) : Prop :=
  ∀ {V : Type} (G : SimpleGraph V), Free G P ↔ Free G Q

/-- An injective containment respecting both signs. -/
def Subpattern (p q : Pattern) : Prop :=
  ∃ e : Fin p.order ↪ Fin q.order,
    (∀ ⦃x y⦄, p.present.Adj x y → q.present.Adj (e x) (e y)) ∧
    (∀ ⦃x y⦄, p.absent.Adj x y → q.absent.Adj (e x) (e y))

/-- Relative to the other constraints, requiring the larger pattern loses no realization at the host level. -/
def Completes (R : Set Pattern) (p q : Pattern) : Prop :=
  Subpattern p q ∧
    ∀ {V : Type} (G : SimpleGraph V), Free G R → Realizes G p → Realizes G q

/-- Every host realizing this pattern already violates another constraint. -/
def Removable (P : Set Pattern) (p : Pattern) : Prop :=
  ∀ {V : Type} (G : SimpleGraph V), Realizes G p → ¬ Free G (P \ {p})

/-- Neither semantic deletion nor strict completion is available. -/
def Irreducible (P : Set Pattern) : Prop :=
  ∀ ⦃p⦄, p ∈ P →
    ¬ Removable P p ∧ (∀ q, Completes (P \ {p}) p q → Subpattern q p)

/-- The fully specified obstructions are the violated hosts all of whose
proper induced subgraphs avoid the patterns. -/
def MinimalObstruction (P : Set Pattern) {n : ℕ} (H : SimpleGraph (Fin n)) : Prop :=
  ¬ Free H P ∧ ∀ m < n, ∀ e : Fin m ↪ Fin n, Free (H.comap e) P

/-- Two finite systems agree everywhere exactly when they agree through the largest pattern order. -/
theorem finite_criterion (P Q : Finset Pattern) :
    Equivalent (↑P) (↑Q) ↔
      ∀ n ≤ max (P.sup Pattern.order) (Q.sup Pattern.order),
        ∀ H : SimpleGraph (Fin n), Free H (↑P) ↔ Free H (↑Q) := by
  sorry

/-- Inclusion is determined by completions of the patterns on the conclusion side. -/
theorem inclusion_criterion (P Q : Set Pattern) :
    (∀ {V : Type} (G : SimpleGraph V), Free G Q → Free G P) ↔
      ∀ p ∈ P, ∀ H : SimpleGraph (Fin p.order), Realizes H p → ¬ Free H Q := by
  sorry

/-- Equivalence is characterized by equality of minimal induced obstructions. -/
theorem canonical_criterion (P Q : Set Pattern) :
    Equivalent P Q ↔
      ∀ n (H : SimpleGraph (Fin n)), MinimalObstruction P H ↔ MinimalObstruction Q H := by
  sorry

/-- Distinct irreducible systems can describe the same class. -/
theorem noncanonical :
    ∃ P Q : Set Pattern, P.Finite ∧ Q.Finite ∧ P ≠ Q ∧
      Equivalent P Q ∧ Irreducible P ∧ Irreducible Q := by
  sorry

/-- Two vertices with the pair left free. -/
def wildcard : Pattern := ⟨2, ⊥, ⊥, fun _ _ h => False.elim h⟩

/-- Two vertices required to be adjacent. -/
def edge : Pattern := ⟨2, ⊤, ⊥, fun _ _ _ h => h⟩

/-- Two vertices required to be nonadjacent. -/
def nonedge : Pattern := ⟨2, ⊥, ⊤, fun _ _ h => False.elim h⟩

/-- Remove a constraint already implied by the others. -/
def DeletionStep (P Q : Set Pattern) : Prop :=
  ∃ p ∈ P, Removable P p ∧ Q = P \ {p}

/-- The wildcard system is terminal. -/
theorem wildcard_irreducible : Irreducible {wildcard} := by
  sorry

/-- The edge and nonedge system is terminal. -/
theorem specified_irreducible : Irreducible {edge, nonedge} := by
  sorry

/-- The three-pattern system admits deletions leading to both terminal systems. -/
theorem deletion_not_confluent :
    DeletionStep {wildcard, edge, nonedge} {edge, nonedge} ∧
    DeletionStep {wildcard, edge, nonedge} {wildcard, nonedge} ∧
    DeletionStep {wildcard, nonedge} {wildcard} := by
  sorry

end ForbiddenPatterns
