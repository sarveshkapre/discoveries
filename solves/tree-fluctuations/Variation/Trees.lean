import Variation.Sum

/-!
# Trees, cuts and uniform attachment

A tree is a single vertex or a root with a first branch and a remaining
tree. Both pieces have their own root, so orders add. Siblings are stored
in reverse birth order. A cut can choose any sibling.

The list `grow t` has one entry per possible parent of the new leaf.
Its first entry grows at the root. The tail can grow in any branch.
-/

namespace Variation

inductive Tree
  | tip
  | put (branch rest : Tree)
  deriving DecidableEq, Repr

namespace Tree

def order : Tree → ℕ
  | tip => 1
  | put a b => a.order + b.order

@[simp] theorem order_tip : tip.order = 1 := rfl

@[simp] theorem order_put (a b : Tree) : (put a b).order = a.order + b.order := rfl

theorem pos (t : Tree) : 0 < t.order := by
  induction t <;> simp [*]

/-- Cut one edge from the root. Keep both sides and their original orientations. -/
def cuts : Tree → List (Tree × Tree)
  | tip => []
  | put a b => (a,b) :: b.cuts.map (fun c => (c.1, put a c.2))

def Cut (t a b : Tree) : Prop := (a,b) ∈ t.cuts

theorem front (a b : Tree) : Cut (put a b) a b := List.mem_cons_self

theorem Cut.behind {a b u : Tree} (h : Cut u a b) (c : Tree) :
    Cut (put c u) a (put c b) :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a,b), h, rfl⟩)

theorem cut_put {x y a b : Tree} :
    Cut (put x y) a b ↔ a = x ∧ b = y ∨ ∃ d, Cut y a d ∧ b = put x d := by
  simp [Cut, cuts, Prod.exists]
  grind

theorem Cut.split {a b u : Tree} (h : Cut u a b) : a.order + b.order = u.order := by
  induction u generalizing b with
  | tip => simp [Cut,cuts] at h
  | put x y _ ih =>
    rcases cut_put.mp h with ⟨rfl,rfl⟩ | ⟨d,g,rfl⟩
    · rfl
    · simp only [order_put]
      have := ih g
      omega

theorem Cut.left {a b u : Tree} (h : Cut u a b) : a.order < u.order := by
  have := h.split
  have := b.pos
  omega

theorem Cut.right {a b u : Tree} (h : Cut u a b) : b.order < u.order := by
  have := h.split
  have := a.pos
  omega

/-- All possibilities except choosing the root. -/
def inside : Tree → List Tree
  | tip => []
  | put a b =>
      ((put tip a :: a.inside).map (fun z => put z b)) ++
      b.inside.map (put a)

/-- Uniformly sampling this list grows exactly one leaf by uniform attachment. -/
def grow (t : Tree) : List Tree := put tip t :: t.inside

@[simp] theorem inside_put (a b : Tree) :
    (put a b).inside = a.grow.map (fun z => put z b) ++ b.inside.map (put a) := rfl

theorem inside_len (t : Tree) : t.inside.length + 1 = t.order := by
  induction t with
  | tip => rfl
  | put a b ha hb =>
    simp only [inside_put, List.length_append, List.length_map, grow, List.length_cons, order_put]
    omega

@[simp] theorem grow_len (t : Tree) : t.grow.length = t.order := t.inside_len

@[simp] theorem grow_order {t z : Tree} (h : z ∈ t.grow) : z.order = t.order+1 := by
  induction t generalizing z with
  | tip =>
    simp [grow, inside] at h
    subst z
    rfl
  | put a b ha hb =>
    rcases List.mem_cons.mp h with rfl | h
    · simp [Nat.add_comm]
    rw [inside_put, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      rw [order_put, ha hu, order_put]
      omega
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
      rw [order_put, hb (List.mem_cons_of_mem _ hu), order_put]
      omega

theorem inside_order {t z : Tree} (h : z ∈ t.inside) : z.order = t.order+1 :=
  grow_order (List.mem_cons_of_mem _ h)

noncomputable section

/-- The mass left out of the sum is the root. -/
theorem cuts_order (t : Tree) : total t.cuts (fun c => c.1.order) + 1 = t.order := by
  induction t with
  | tip => simp [cuts]
  | put a b _ h =>
    simp only [cuts,total.cons,total.map,order_put,Nat.cast_add]
    rw [add_assoc, h]

end
end Tree
end Variation
