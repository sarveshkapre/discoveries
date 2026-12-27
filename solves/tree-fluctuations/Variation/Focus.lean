import Variation.Shared

/-!
# Reaching a connected piece from above

Skipping a root outside a connected set loses no vertices of it.
If the set has a distinguished point where all outside edges enter,
descent reaches that point first.
-/

noncomputable section
namespace Variation.Graph
open Variation.Tree Finset

variable {G : Net} {S T V A B : Vertices} {t u v : Tree} {r x y : Label}

/-- The entire downward tree rooted at a vertex of t. -/
inductive Below : Tree → Tree → Prop
  | here (t : Tree) : Below t t
  | next {t x a z : Tree} : Cut t x a → Below x z → Below t z

theorem Below.trans (p : Below t u) (q : Below u v) : Below t v := by
  induction p with
  | here => exact q
  | next w _ ih => exact .next w (ih q)

theorem Below.score (p : Below t u) (x : Tree) : R x u ≤ extend R t x := by
  rw [R_symm]
  induction p with
  | here => exact walk_start (fun z => R z x) _
  | next w _ ih =>
    exact ih.trans ((le_add_of_nonneg_left (R_nonneg _ _)).trans
      (walk_next (fun z => R z x) w))

theorem Bridge.all_left (p : Bridge G A B x y) (h : Linked G S) (sub : S ⊆ A ∪ B)
    (hr : r ∈ S) (ra : r ∈ A) (hmiss : y ∉ S) : S ⊆ A := by
  intro z hz
  rcases mem_union.mp (sub hz) with w | w
  · exact w
  exact (hmiss (p.crossing h sub hr ra hz w).2).elim

theorem focus (d : Draw G t V x) (h : Linked G S) (sub : S ⊆ V) (ne : S.Nonempty) :
    ∃ u A y, Below t u ∧ Draw G u A y ∧ S ⊆ A ∧ y ∈ S := by
  induction t using (measure Tree.order).wf.induction generalizing x V with
  | h t ih =>
    by_cases e : x ∈ S
    · exact ⟨t,V,x,.here _,d,sub,e⟩
    obtain ⟨z,hz⟩ := ne
    obtain ⟨u,a,A,B,y,c,rfl,du,_,p,w⟩ := d.branch (sub hz) (by rintro rfl; exact e hz)
    obtain ⟨v,W,j,q,g,f,k⟩ := ih u c.left du (p.all_left h sub hz w e)
    exact ⟨v,W,j,.next c q,g,f,k⟩

theorem focus_at (d : Draw G t V x) (h : Linked G S) (sub : S ⊆ V) (hx : x ∈ S)
    (l : Linked G T) (u : T ⊆ S) (hr : r ∈ T) (start : x ∈ T → x = r)
    (gate : ∀ a ∈ T, ∀ b ∈ S, b ∉ T → G.Adj a b → a = r) :
    ∃ v A, Below t v ∧ Draw G v A r ∧ T ⊆ A := by
  induction t using (measure Tree.order).wf.induction generalizing x V S with
  | h t ih =>
    by_cases e : x ∈ T
    · have := start e
      subst x
      exact ⟨t,V,.here _,d,Subset.trans u sub⟩
    obtain ⟨v,a,A,B,y,c,rfl,dv,_,p,w⟩ := d.branch (sub (u hr))
      (by rintro rfl; exact e hr)
    have q := p.all_left l (Subset.trans u sub) hr w e
    have hy := (p.crossing h sub (u hr) w hx p.right).1
    have newgate (a) (ha : a ∈ T) (b) (hb : b ∈ S ∩ A) :=
      gate a ha b (mem_inter.mp hb).1
    have z : T ⊆ S ∩ A := subset_inter u q
    have top (k : y ∈ T) := gate y k x hx e p.edge
    obtain ⟨b,W,low,f,j⟩ := ih v c.left dv (p.linked_left h sub) inter_subset_right
      (mem_inter.mpr ⟨hy,p.left⟩) z top newgate
    exact ⟨b,W,.next c low,f,j⟩

end Variation.Graph
