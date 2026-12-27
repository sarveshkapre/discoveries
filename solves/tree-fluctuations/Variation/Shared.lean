import Variation.Draw

/-!
# The same root in both drawings

A connected set meeting both sides of a cut must use the crossing
edge. If the second drawing uses the same edge, the assignment of
vertices to sides is identical. We can therefore peel recursively.
-/

noncomputable section
namespace Variation.Graph
open Variation.Tree Finset

variable {G : Net} {A B C D S T V W : Vertices} {t u : Tree} {x y : Label}

theorem Bridge.side (p : Bridge G A B x y) {i j : Label}
    (hi : i ∈ A ∪ B) (hj : j ∈ A ∪ B) (e : G.Adj i j) :
    (i ∈ A ↔ j ∈ A) ↔ ¬(i = x ∧ j = y ∨ i = y ∧ j = x) := by
  have v := disjoint_left.mp p.apart.symm p.right
  constructor
  · rintro g (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact v (g.mp p.left)
    exact v (g.mpr p.left)
  · intro h
    constructor
    · intro w
      rcases mem_union.mp hj with w' | w'
      · exact w'
      exact (h (.inl (p.only w w' e))).elim
    intro w
    rcases mem_union.mp hi with w' | w'
    · exact w'
    exact (h (.inr (p.only w w' e.symm).symm)).elim

theorem Bridge.same (p : Bridge G A B x y) (q : Bridge G C D x y) (h : Linked G S)
    (rx : x ∈ S) (l : S ⊆ A ∪ B) (r : S ⊆ C ∪ D) : S ∩ A = S ∩ C := by
  have w := h (fun z => z ∈ A ↔ z ∈ C) (by
    intro i hi j hj e
    have t := (p.side (l hi) (l hj) e).trans (q.side (r hi) (r hj) e).symm
    tauto)
  ext z
  by_cases v : z ∈ S
  · have same := (w x rx z v).mp (iff_of_true p.left q.left)
    simp only [mem_inter,same]
  simp [v]

theorem parts (h : S ⊆ A ∪ B) (d : Disjoint A B) :
    S.card = (S ∩ A).card + (S ∩ B).card := by
  have w : Disjoint (S ∩ A) (S ∩ B) :=
    disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right d)
  rw [← card_union_of_disjoint w,← inter_union_distrib_left,inter_eq_left.mpr h]

theorem rooted_match (dt : Draw G t V x) (du : Draw G u W x) (h : Linked G S)
    (st : S ⊆ V) (su : S ⊆ W) (hx : x ∈ S) : Match t u S.card := by
  induction t using (measure Tree.order).wf.induction generalizing u x S V W with
  | h t ih =>
    by_cases only : ∀ z ∈ S, z = x
    · have e : S = {x} := by
        exact Subset.antisymm (fun z hz => mem_singleton.mpr (only z hz)) (singleton_subset_iff.mpr hx)
      rw [e,card_singleton]
      exact .root _ _
    push Not at only
    obtain ⟨z,hz,ne⟩ := only
    obtain ⟨a,b,A,B,y,cut,rfl,da,db,p,za⟩ := dt.branch (st hz) ne
    have hy := (p.crossing h st hz za hx p.right).1
    have yx : y ≠ x := p.edge.ne
    obtain ⟨c,d,C,D,f,g,rfl,dc,dd,q,yc⟩ := du.branch (su hy) yx
    have e := (q.only yc q.right p.edge).1
    subst f
    have eq := p.same q h hy st su
    have vs : S ⊆ B ∪ A := by rw [union_comm]; exact st
    have ws : S ⊆ D ∪ C := by rw [union_comm]; exact su
    have eq' := p.flip.same q.flip h hx vs ws
    rw [parts st p.apart]
    refine .join cut g (ih a cut.left da dc (p.linked_left h st) inter_subset_right ?_
      (mem_inter.mpr ⟨hy,p.left⟩)) (ih b cut.right db dd (p.flip.linked_left h vs)
        inter_subset_right ?_ (mem_inter.mpr ⟨hx,p.right⟩))
    · rw [eq]
      exact inter_subset_right
    rw [eq']
    exact inter_subset_right

end Variation.Graph
