import Variation.ConnectedBound
import Variation.Labels

/-!
# A second formulation of the free optimum in mathlib graphs

Use a common label on each pair of identified vertices and leave
private labels available for any remaining vertices. In the shared
simple graph the connected set inherits exactly the same edges in
both drawings. No roots, orientation or special path are required
of this set. The matching criterion in this file has no dependence
on the definition of a path certificate.
-/

noncomputable section
namespace Variation.Graph
open Variation.Tree Finset

/-- Give simultaneously matched vertices the same labels. -/
theorem draw_match {t u : Tree} {n : ℕ} (h : Match t u n) (r : Label) (k : ℕ) :
    ∃ V W S, Draw words t V r ∧ Draw words u W r ∧ (∀ x ∈ V, room r k x) ∧
      (∀ x ∈ W, room r k x) ∧ S ⊆ V ∧ S ⊆ W ∧ r ∈ S ∧ Linked words S ∧ S.card = n := by
  induction h generalizing r k with
  | root t u =>
    obtain ⟨V,dv,hv⟩ := draw_any t r k
    obtain ⟨W,dw,hw⟩ := draw_any u r k
    exact ⟨V,W,{r},dv,dw,hv,hw,singleton_subset_iff.mpr dv.mem,
      singleton_subset_iff.mpr dw.mem,mem_singleton_self _,linked_singleton _ _,card_singleton _⟩
  | join p q _ _ first rest =>
    obtain ⟨V,W,S,dv,dw,hv,hw,sv,sw,ms,ls,cs⟩ := first (k::r) 0
    obtain ⟨A,B,T,da,db,ha,hb,ta,tb,mt,lt,ct⟩ := rest r (k+1)
    have av := word_bridge hv ha dv.mem da.mem
    have bw := word_bridge hw hb dw.mem db.mem
    have ne := disjoint_of_subset_left sv (disjoint_of_subset_right ta av.apart)
    refine ⟨V ∪ A,W ∪ B,S ∪ T,assemble p dv da av, assemble q dw db bw,
      rooms hv ha,rooms hw hb,union_subset_union sv ta,union_subset_union sw tb,
      mem_union_right _ mt, ls.glue lt ms mt av.edge,?_⟩
    rw [card_union_of_disjoint ne,cs,ct]

/-- A common connected vertex set. Both induced graphs are literally
the same on S. The ambient graph is existentially quantified, so
the two copies may use arbitrary labelings. -/
def Shared (t u : Tree) (k : ℕ) : Prop :=
  ∃ (G : Net) (V W S : Vertices) (x y : Label),
    Draw G t V x ∧ Draw G u W y ∧ S ⊆ V ∧ S ⊆ W ∧
    (G.induce (S : Set Label)).Connected ∧ S.card = k

theorem shared_of_match {t u : Tree} {k : ℕ} (h : Match t u k) : Shared t u k := by
  obtain ⟨V,W,S,d,e,_,_,l,r,p,c,q⟩ := draw_match h [] 0
  exact ⟨_,_,_,_,_,_,d,e,l,r,c.connected ⟨_,p⟩,q⟩

theorem Shared.order {t u : Tree} {k : ℕ} (h : Shared t u k) : k ≤ t.order := by
  obtain ⟨_,_,_,_,_,_,d,_,l,_,_,rfl⟩ := h
  exact (card_le_card l).trans_eq d.order

open scoped Classical

def largest (t u : Tree) := Nat.findGreatest (Shared t u) t.order

theorem found (t u : Tree) : Shared t u (largest t u) :=
  Nat.findGreatest_spec t.pos (shared_of_match (.root t u))

theorem Shared.le {t u : Tree} {k : ℕ} (h : Shared t u k) : k ≤ largest t u :=
  Nat.le_findGreatest h.order h

/-- The largest order of a connected vertex set in two copies. -/
def size (t u : Tree) : ℝ := largest t u

theorem lower (t u : Tree) : R t u ≤ size t u :=
  Nat.cast_le.mpr (shared_of_match (optimal t u)).le

theorem higher (t u : Tree) : size t u ≤ U t u := by
  have claim {k : ℕ} (h : Shared t u k) : (k:ℝ) ≤ U t u := by
    obtain ⟨G,V,W,S,x,y,d,e,l,r,c,rfl⟩ := h
    obtain ⟨v⟩ := c.nonempty
    exact upper d e (linked_of_connected c) ⟨v.1,v.2⟩ l r
  exact claim (found t u)

end Variation.Graph
