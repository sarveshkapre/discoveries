import Variation.WalkBound

/-!
# Forgetting the roots

A certificate picks a downward path anywhere in each tree and pairs
the paths in opposite order. At every paired position, it matches the
two bushes left after cutting the path edges. This is the path between
the two projections of the original roots onto the common tree.
A singleton path permits a rooted match starting at any two vertices.

`Route` stores the successive bushes in forward order. A skipped
edge occurs before the path starts. During a path, the side tree
and the continuing child are disjoint by construction.
-/

noncomputable section
namespace Variation
open Variation.Tree

/-- Start the downward path at the indicated vertex. -/
inductive Route : Tree → List Tree → Prop
  | endAt (t) : Route t [t]
  | follow {t x a tail} : Cut t x a → Route x tail → Route t (a :: tail)

/-- Choose the initial vertex anywhere below or at the original root. -/
inductive From : Tree → List Tree → Prop
  | start {t xs} : Route t xs → From t xs
  | skip {t x a xs} : Cut t x a → From x xs → From t xs

/-- Pair one bush per position, allowing every size certified by `Match`. -/
inductive Bushes : List Tree → List Tree → ℕ → Prop
  | done : Bushes [] [] 0
  | more {x y xs ys i j} : Match x y i → Bushes xs ys j → Bushes (x::xs) (y::ys) (i+j)

/-- The two hosts generally have different nearest vertices.
Their orientation is reversed only along the selected paths. -/
def Free (t u : Tree) (k : ℕ) : Prop :=
  ∃ xs ys, From t xs ∧ From u ys ∧ Bushes xs ys.reverse k

theorem Match.free {t u : Tree} {k : ℕ} (h : Match t u k) : Free t u k :=
  ⟨[t],[u],.start (.endAt _),.start (.endAt _),.more h .done⟩

theorem From.order {t : Tree} {xs : List Tree} (h : From t xs) :
    (xs.map Tree.order).sum ≤ t.order := by
  induction h with
  | skip p _ ih => exact ih.trans p.left.le
  | start r =>
    induction r with
    | endAt => simp
    | follow p _ ih =>
      simp only [List.map_cons,List.sum_cons]
      have := p.split
      omega

theorem Free.order {t u : Tree} {k : ℕ} (h : Free t u k) : k ≤ t.order := by
  obtain ⟨xs,ys,l,_,b⟩ := h
  refine le_trans ?_ l.order
  generalize ys.reverse = zs at b
  clear l
  induction b with
  | done => simp
  | more m _ ih =>
    rw [List.map_cons,List.sum_cons]
    exact Nat.add_le_add m.left ih

open scoped Classical

def freeSize (t u : Tree) := Nat.findGreatest (Free t u) t.order

theorem free_best (t u : Tree) : Free t u (freeSize t u) :=
  Nat.findGreatest_spec t.pos (Match.root t u).free

theorem Free.le {t u : Tree} {k : ℕ} (h : Free t u k) : k ≤ freeSize t u :=
  Nat.le_findGreatest h.order h

/-- The unrestricted optimum as a real-valued random variable. -/
def X (t u : Tree) : ℝ := freeSize t u

theorem rooted_le_free (t u : Tree) : R t u ≤ X t u :=
  Nat.cast_le.mpr (optimal _ _).free.le

/-- No amount of reversing the paths can increase a single bush
beyond the relaxed value of the opposite host. -/
theorem From.branch {u : Tree} {ys : List Tree} (h : From u ys) (x : Tree)
    {y : Tree} (hy : y ∈ ys) : R x y ≤ extend R u x := by
  have up {t v w : Tree} (c : Cut t v w) :
      extend R v x ≤ extend R t x :=
    (le_add_of_nonneg_left (R_nonneg _ _)).trans (walk_next (fun z => R z x) c)
  rw [R_symm]
  induction h with
  | skip p _ ih => exact (ih hy).trans (up p)
  | start r =>
    induction r with
    | endAt t =>
      obtain rfl := List.mem_singleton.mp hy
      exact walk_start (fun v => R v x) _
    | follow p _ ih =>
      rcases List.mem_cons.mp hy with rfl | e
      · exact (R_add_left p x).trans (walk_start (fun v => R v x) _)
      exact (ih e).trans (up p)

private theorem route_bound {t u : Tree} {xs ys : List Tree} {k : ℕ}
    (p : Route t xs) (b : Bushes xs ys k)
    (h : ∀ x y, y ∈ ys → R x y ≤ extend R u x) :
    (k:ℝ) ≤ U t u := by
  induction p generalizing ys k with
  | endAt t =>
    cases b with
    | more m z =>
      cases z
      rw [Nat.add_zero]
      exact (Nat.cast_le.mpr m.le).trans ((h _ _ List.mem_cons_self).trans
        (walk_start (fun v => extend R u v) t))
  | follow p _ ih =>
    cases b with
    | more m z =>
      rw [Nat.cast_add]
      refine le_trans (add_le_add ?_ (ih z fun x y e => h x y (List.mem_cons_of_mem _ e)))
        (walk_next (fun v => extend R u v) p)
      exact (Nat.cast_le.mpr m.le).trans ((R_add_left p _).trans (h _ _ List.mem_cons_self))

theorem Free.upper {t u : Tree} {k : ℕ} (h : Free t u k) : (k:ℝ) ≤ U t u := by
  obtain ⟨xs,ys,p,q,b⟩ := h
  induction p with
  | start z =>
    exact route_bound z b fun x _ e => q.branch x (List.mem_reverse.mp e)
  | skip z _ ih =>
    refine (ih b).trans ?_
    exact (le_add_of_nonneg_left ((R_nonneg _ _).trans (walk_start (fun v => R v _) u))).trans
      (walk_next (fun x => extend R u x) z)

theorem free_le_upper (t u : Tree) : X t u ≤ U t u := (free_best _ _).upper

end Variation
