module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace RainbowTen

/-- Eight possible edge colors. -/
abbrev Color := Fin 8

/-- Every vertex is incident to an edge of every color. -/
def SpanningColors {V : Type*} (G : SimpleGraph V) (c : G.edgeSet → Color) : Prop :=
  ∀ v k, ∃ e : G.edgeSet, v ∈ e.val ∧ c e = k

/-- Five edges cover every vertex exactly once and have pairwise different colors. -/
def RainbowPerfect {V : Type*} (G : SimpleGraph V) (c : G.edgeSet → Color) : Prop :=
  ∃ m : Finset G.edgeSet, m.card = 5 ∧
    (∀ v : V, ∃! e : G.edgeSet, e ∈ m ∧ v ∈ e.val) ∧ Set.InjOn c ↑m

/-- Ten vertices and eight spanning color classes force a rainbow perfect matching. -/
theorem rainbow_perfect_matching_of_eight_spanning_colors
    {V : Type*} [Fintype V] (size : Fintype.card V = 10)
    (G : SimpleGraph V) (c : G.edgeSet → Fin 8) (h : SpanningColors G c) :
    RainbowPerfect G c := by
  sorry

end RainbowTen
