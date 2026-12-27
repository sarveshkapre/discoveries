import Variation.Links

/-!
# Realizing an ordered construction as an undirected graph

A drawing labels the vertices in an ambient simple graph. Joining
a branch introduces exactly one edge between disjoint vertex sets.
The order of addition affects no adjacency. The two cut lemmas
allow any recorded branch to be the last one joined.
-/

noncomputable section
namespace Variation.Graph
open Variation.Tree Finset

inductive Draw (G : Net) : Tree → Vertices → Label → Prop
  | root (v : Label) : Draw G tip {v} v
  | join {x a : Tree} {A B : Vertices} {r s : Label} : Draw G x A r → Draw G a B s →
      Bridge G A B r s → Draw G (put x a) (A ∪ B) s

variable {G : Net} {V A B C : Vertices} {t x a : Tree} {r s u : Label}

theorem Draw.mem (d : Draw G t V r) : r ∈ V := by
  cases d with
  | root => simp
  | join _ _ h => exact mem_union_right _ h.right

theorem Draw.order (d : Draw G t V r) : V.card = t.order := by
  induction d with
  | root => simp
  | join _ _ h x y => rw [card_union_of_disjoint h.apart,x,y,order_put]

theorem Draw.linked (d : Draw G t V r) : Linked G V := by
  induction d with
  | root => exact linked_singleton _ _
  | join _ _ h x y => exact x.glue y h.left h.right h.edge

theorem Bridge.exchange (h : Bridge G A (B ∪ C) r s) (g : Bridge G B C u s) :
    Bridge G A C r s ∧ Bridge G B (A ∪ C) u s := by
  obtain ⟨ab,ac⟩ := disjoint_union_right.mp h.apart
  refine ⟨⟨h.left,g.right,ac,h.edge,fun ha hc => h.only ha (mem_union_right _ hc)⟩,
    ⟨g.left,mem_union_right _ g.right,disjoint_union_right.mpr ⟨ab.symm,g.apart⟩,g.edge,?_⟩⟩
  intro i j hi hj e
  rcases mem_union.mp hj with w | w
  · obtain ⟨_,q⟩ := h.only w (mem_union_left _ hi) e.symm
    exact (disjoint_left.mp g.apart hi (q.symm ▸ g.right)).elim
  exact g.only hi w e

theorem Draw.cut (d : Draw G t V s) (p : Cut t x a) :
    ∃ A B r, V = A ∪ B ∧ Draw G x A r ∧ Draw G a B s ∧ Bridge G A B r s := by
  induction d generalizing a with
  | root => simp [Cut,cuts] at p
  | @join y b D E v u dy db g _ ih =>
    rcases cut_put.mp p with ⟨rfl,rfl⟩ | ⟨b',h,rfl⟩
    · exact ⟨D,E,v,rfl,dy,db,g⟩
    obtain ⟨F,J,r,rfl,df,dj,bj⟩ := ih h
    obtain ⟨p₁,p₂⟩ := g.exchange bj
    exact ⟨F,D ∪ J,r,union_left_comm _ _ _,df,.join dy dj p₁,p₂⟩

theorem assemble (p : Cut t x a) (left : Draw G x A r) (right : Draw G a B s)
    (h : Bridge G A B r s) : Draw G t (A ∪ B) s := by
  induction t generalizing a B with
  | tip => simp [Cut,cuts] at p
  | put d e _ ih =>
    rcases cut_put.mp p with ⟨rfl,rfl⟩ | ⟨z,q,rfl⟩
    · exact .join left right h
    cases right with
    | @join _ _ F J _ _ fd j b =>
      obtain ⟨p₁,p₂⟩ := h.exchange b
      rw [union_left_comm]
      exact .join fd (ih q j p₁) p₂

/-- Every vertex other than the root lies in one of its branches. -/
theorem Draw.branch (d : Draw G t V s) (w : u ∈ V) (ne : u ≠ s) :
    ∃ x a A B r, Cut t x a ∧ V = A ∪ B ∧ Draw G x A r ∧
      Draw G a B s ∧ Bridge G A B r s ∧ u ∈ A := by
  induction d with
  | root => exact (ne (mem_singleton.mp w)).elim
  | @join y b D E v z dy db g _ ih =>
    rcases mem_union.mp w with l | q
    · exact ⟨y,b,D,E,v,front _ _,rfl,dy,db,g,l⟩
    obtain ⟨x,a,A,B,r,h,rfl,d₁,d₂,f,e⟩ := ih q ne
    obtain ⟨p₁,p₂⟩ := g.exchange f
    exact ⟨x,put y a,A,D ∪ B,r,h.behind _,union_left_comm _ _ _,d₁,.join dy d₂ p₁,p₂,e⟩

end Variation.Graph
