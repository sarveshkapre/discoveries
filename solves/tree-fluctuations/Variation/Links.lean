import Variation.Free
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Connected vertex sets in an ordinary simple graph

A predicate constant along edges is constant on a connected set.
We use this form of connectivity when working with the two sides
of a cut, and convert both ways to mathlib's `Connected`.
-/

noncomputable section
namespace Variation.Graph
open Finset

/-- A countable supply of distinct vertex labels. -/
abbrev Label := List ℕ
abbrev Vertices := Finset Label
abbrev Net := SimpleGraph Label

def Linked (G : Net) (S : Vertices) :=
  ∀ P : Label → Prop, (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → (P x ↔ P y)) →
    ∀ x ∈ S, ∀ y ∈ S, P x ↔ P y

variable {G : Net} {V A B S : Vertices} {r s : Label}

theorem linked_of_connected (c : (G.induce (S : Set Label)).Connected) : Linked G S := by
  intro P h x hx y hy
  have go {a b : (S : Set Label)} (w : (G.induce (S : Set Label)).Walk a b) :
      P a.1 ↔ P b.1 := by
    induction w with
    | nil => exact Iff.rfl
    | cons e _ ih => exact (h _ (Subtype.property _) _ (Subtype.property _) e).trans ih
  exact (c.preconnected ⟨x,hx⟩ ⟨y,hy⟩).elim go

theorem Linked.connected (c : Linked G S) (ne : S.Nonempty) :
    (G.induce (S : Set Label)).Connected := by
  obtain ⟨v,hv⟩ := ne
  let _ : Nonempty (S : Set Label) := ⟨⟨v,hv⟩⟩
  constructor
  intro a b
  let F := G.induce (S : Set Label)
  let P := fun y => ∃ h : y ∈ (S : Set Label), F.Reachable a ⟨y,h⟩
  have step (x) (hx : x ∈ S) (y) (hy : y ∈ S) (e : G.Adj x y) : P x ↔ P y := by
    have f : F.Adj ⟨x,hx⟩ ⟨y,hy⟩ := e
    exact ⟨fun ⟨_,h⟩ => ⟨hy,h.trans f.reachable⟩,fun ⟨_,h⟩ => ⟨hx,h.trans f.symm.reachable⟩⟩
  obtain ⟨_,w⟩ := (c P step a.1 a.2 b.1 b.2).mp ⟨a.2,.rfl⟩
  exact w

theorem linked_singleton (G : Net) (x : Label) : Linked G {x} := by
  intro P _ a ha b hb
  rw [mem_singleton.mp ha,mem_singleton.mp hb]

theorem Linked.glue (a : Linked G A) (b : Linked G B)
    (hr : r ∈ A) (hs : s ∈ B) (e : G.Adj r s) : Linked G (A ∪ B) := by
  intro P h x hx y hy
  have wa := a P (fun i hi j hj => h i (mem_union_left _ hi) j (mem_union_left _ hj))
  have wb := b P (fun i hi j hj => h i (mem_union_right _ hi) j (mem_union_right _ hj))
  have m := h _ (mem_union_left _ hr) _ (mem_union_right _ hs) e
  have w (v) (hv : v ∈ A ∪ B) : P v ↔ P s := by
    rcases mem_union.mp hv with v | v
    · exact (wa _ v _ hr).trans m
    exact wb _ v _ hs
  exact (w x hx).trans (w y hy).symm

/-- The roots belong to the indicated sets. The only edge from one
set to the other is the edge between the two roots. -/
structure Bridge (G : Net) (A B : Vertices) (r s : Label) : Prop where
  left : r ∈ A
  right : s ∈ B
  apart : Disjoint A B
  edge : G.Adj r s
  only : ∀ {x y}, x ∈ A → y ∈ B → G.Adj x y → x = r ∧ y = s

namespace Bridge

theorem flip (h : Bridge G A B r s) : Bridge G B A s r :=
  ⟨h.right,h.left,h.apart.symm,h.edge.symm,fun hx hy e => (h.only hy hx e.symm).symm⟩

theorem crossing (h : Bridge G A B r s) (l : Linked G S) (sub : S ⊆ A ∪ B)
    {x y : Label} (hx : x ∈ S) (ha : x ∈ A) (hy : y ∈ S) (hb : y ∈ B) :
    r ∈ S ∧ s ∈ S := by
  by_contra z
  have step (i) (hi : i ∈ S) (j) (hj : j ∈ S) (e : G.Adj i j) :
      i ∈ A ↔ j ∈ A := by
    constructor
    · intro p
      rcases mem_union.mp (sub hj) with w | w
      · exact w
      obtain ⟨rfl,rfl⟩ := h.only p w e
      exact (z ⟨hi,hj⟩).elim
    · intro p
      rcases mem_union.mp (sub hi) with w | w
      · exact w
      obtain ⟨rfl,rfl⟩ := h.only p w e.symm
      exact (z ⟨hj,hi⟩).elim
  exact disjoint_left.mp h.apart ((l _ step x hx y hy).mp ha) hb

theorem linked_left (h : Bridge G A B r s) (l : Linked G S) (sub : S ⊆ A ∪ B) :
    Linked G (S ∩ A) := by
  intro P q x hx y hy
  let Q := fun z => P (if z ∈ A then z else r)
  have step (i) (hi : i ∈ S) (j) (hj : j ∈ S) (e : G.Adj i j) : Q i ↔ Q j := by
    unfold Q
    split_ifs with a b b
    · exact q i (mem_inter.mpr ⟨hi,a⟩) j (mem_inter.mpr ⟨hj,b⟩) e
    · have u := (h.only a ((mem_union.mp (sub hj)).resolve_left b) e).1
      rw [u]
    · have u := (h.only b ((mem_union.mp (sub hi)).resolve_left a) e.symm).1
      rw [u]
    · exact Iff.rfl
  have w := l Q step _ (mem_inter.mp hx).1 _ (mem_inter.mp hy).1
  simpa only [Q,if_pos (mem_inter.mp hx).2,if_pos (mem_inter.mp hy).2] using w

end Bridge
end Variation.Graph
