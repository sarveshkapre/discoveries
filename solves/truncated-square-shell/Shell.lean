import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Logic.Relation
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-!
# Counterexample to the truncated-square shell formula

Source: https://oeis.org/A394511 (Peter Exley, 2026).

An octagon is indexed by its square-lattice center. A square is indexed by
its lower-left octagon, and meets all four octagons at that lattice face.
The conjecture that the minimum shell is a corona is a separate question.
-/

namespace Exley

inductive Tile where
  | octagon (x y : ℤ)
  | square (x y : ℤ)
  deriving DecidableEq

open Tile

def Adj : Tile → Tile → Prop
  | octagon x y, octagon u v =>
      (x = u ∧ (v = y + 1 ∨ y = v + 1)) ∨ (y = v ∧ (u = x + 1 ∨ x = u + 1))
  | octagon x y, square u v => u ≤ x ∧ x ≤ u + 1 ∧ v ≤ y ∧ y ≤ v + 1
  | square u v, octagon x y => u ≤ x ∧ x ≤ u + 1 ∧ v ≤ y ∧ y ≤ v + 1
  | square .., square .. => False

/-- Tile-to-tile reachability using only tiles in the given set. -/
def Reach (s : Set Tile) : Tile → Tile → Prop :=
  Relation.EqvGen (fun x y => x ∈ s ∧ y ∈ s ∧ Adj x y)

def Connected (s : Set Tile) : Prop :=
  ∀ ⦃x y⦄, x ∈ s → y ∈ s → Reach s x y

/-- The hole, shell and exterior obey the conditions in OEIS A394511. -/
def Enclosing (h s : Finset Tile) : Prop :=
  h.Nonempty ∧ s.Nonempty ∧ Disjoint h s ∧
    Connected (h : Set Tile) ∧ Connected (s : Set Tile) ∧
    Connected ((h : Set Tile) ∪ (s : Set Tile))ᶜ ∧
    ∀ a ∈ h, ∀ b, Adj a b → b ∈ h ∨ b ∈ s

def sizes (n : ℕ) : Set ℕ :=
  {k | ∃ h s : Finset Tile, h.card = n ∧ s.card = k ∧ Enclosing h s}

/-- Numerical clause of the source conjecture, with the ceiling at integer indices. -/
def Conjecture : Prop := ∀ n : ℕ, 6 ≤ n → IsLeast (sizes n) (2 * ((n + 21) / 5))

instance (x y : Tile) : Decidable (Adj x y) := by
  cases x <;> cases y <;> unfold Adj <;> infer_instance

private noncomputable def rectangle (f : ℤ → ℤ → Tile) (a b c d : ℤ) : Finset Tile :=
  ((Finset.Icc a b).product (Finset.Icc c d)).image (fun p => f p.1 p.2)

private def inside (x : ℤ) : Prop := 0 ≤ x ∧ x ≤ 3
private def onEdge (x : ℤ) : Prop := x = -1 ∨ x = 4
private def squareBand (x : ℤ) : Prop := -1 ≤ x ∧ x ≤ 3
private def corner (x : ℤ) : Prop := x = -1 ∨ x = 3

private noncomputable def hole : Finset Tile :=
  rectangle octagon 0 3 0 3 ∪ rectangle square 0 2 (-1) 3 ∪
    rectangle square (-1) (-1) 0 2 ∪ rectangle square 3 3 0 2

private noncomputable def shell : Finset Tile :=
  rectangle octagon (-1) (-1) 0 3 ∪ rectangle octagon 4 4 0 3 ∪
    rectangle octagon 0 3 (-1) (-1) ∪ rectangle octagon 0 3 4 4 ∪
    {square (-1) (-1), square (-1) 3, square 3 (-1), square 3 3}

private def outside : Set Tile := ((hole : Set Tile) ∪ (shell : Set Tile))ᶜ

private lemma hole_oct (x y : ℤ) : octagon x y ∈ hole ↔ inside x ∧ inside y := by
  simp [hole, rectangle, inside]

private lemma hole_square (x y : ℤ) :
    square x y ∈ hole ↔ squareBand x ∧ squareBand y ∧ ¬(corner x ∧ corner y) := by
  simp [hole, rectangle, squareBand, corner]
  omega

private lemma shell_oct (x y : ℤ) :
    octagon x y ∈ shell ↔ (onEdge x ∧ inside y) ∨ (inside x ∧ onEdge y) := by
  simp [shell, rectangle, onEdge, inside]
  omega

private lemma shell_square (x y : ℤ) : square x y ∈ shell ↔ corner x ∧ corner y := by
  simp [shell, rectangle, corner]
  omega

private lemma exterior_square (x y : ℤ) :
    square x y ∈ outside ↔ x ≤ -2 ∨ 4 ≤ x ∨ y ≤ -2 ∨ 4 ≤ y := by
  simp only [outside, Set.mem_compl_iff, Set.mem_union, Finset.mem_coe,
    hole_square, shell_square, squareBand, corner]
  omega

private lemma exterior_oct (x y : ℤ) :
    octagon x y ∈ outside ↔ x ≤ -2 ∨ 5 ≤ x ∨ y ≤ -2 ∨ 5 ≤ y ∨
      (onEdge x ∧ onEdge y) := by
  simp only [outside, Set.mem_compl_iff, Set.mem_union, Finset.mem_coe,
    hole_oct, shell_oct, inside, onEdge]
  omega

private lemma step {s : Set Tile} {a b : Tile} (ha : a ∈ s) (hb : b ∈ s)
    (h : Adj a b) : Reach s a b := .rel _ _ ⟨ha,hb,h⟩

private lemma line {s : Set Tile} (f : ℤ → Tile) (hf : ∀ z, f z ∈ s)
    (he : ∀ z, Adj (f z) (f (z+1))) (x y : ℤ) : Reach s (f x) (f y) := by
  have up (a b : ℤ) (h : a ≤ b) : Reach s (f a) (f b) := by
    exact Int.leInduction (motive := fun b _ => Reach s (f a) (f b))
      (.refl _) (fun b _ ih => .trans _ _ _ ih (step (hf b) (hf (b+1)) (he b))) b h
  rcases le_total x y with h|h
  · exact up x y h
  · exact .symm _ _ (up y x h)

private lemma vertical (x y : ℤ) (hx : x ≤ -2 ∨ 5 ≤ x) :
    Reach outside (octagon x y) (octagon x (-2)) := by
  apply line (fun z => octagon x z)
  · intro z
    apply (exterior_oct x z).mpr
    omega
  · intro z
    exact Or.inl ⟨rfl, Or.inl rfl⟩

private lemma horizontal (x y : ℤ) (hy : y ≤ -2 ∨ 5 ≤ y) :
    Reach outside (octagon x y) (octagon (-2) y) := by
  apply line (fun z => octagon z y)
  · intro z
    apply (exterior_oct z y).mpr
    omega
  · intro z
    exact Or.inr ⟨rfl, Or.inl rfl⟩

private lemma outsideOctToAnchor {x y : ℤ} (h : octagon x y ∈ outside) :
    Reach outside (octagon x y) (octagon (-2) (-2)) := by
  have fromX (u v : ℤ) (hu : u ≤ -2 ∨ 5 ≤ u) :
      Reach outside (octagon u v) (octagon (-2) (-2)) :=
    .trans _ _ _ (vertical u v hu) (horizontal u (-2) (Or.inl (by omega)))
  have fromY (u v : ℤ) (hv : v ≤ -2 ∨ 5 ≤ v) :
      Reach outside (octagon u v) (octagon (-2) (-2)) :=
    .trans _ _ _ (horizontal u v hv) (vertical (-2) v (Or.inl (by omega)))
  rcases (exterior_oct x y).mp h with h₁|h₂|h₃|h₄|⟨hx,_⟩
  · exact fromX _ _ (Or.inl h₁)
  · exact fromX _ _ (Or.inr h₂)
  · exact fromY _ _ (Or.inl h₃)
  · exact fromY _ _ (Or.inr h₄)
  · rcases hx with rfl|rfl
    · exact .trans _ _ _
        (step h ((exterior_oct (-2) y).mpr (by omega)) (Or.inr ⟨rfl, Or.inr rfl⟩))
        (fromX (-2) y (by omega))
    · exact .trans _ _ _
        (step h ((exterior_oct 5 y).mpr (by omega)) (Or.inr ⟨rfl, Or.inl rfl⟩))
        (fromX 5 y (by omega))

private lemma outsideToAnchor {a : Tile} (ha : a ∈ outside) :
    Reach outside a (octagon (-2) (-2)) := by
  cases a with
  | octagon x y => exact outsideOctToAnchor ha
  | square x y =>
    rcases (exterior_square x y).mp ha with hx|hx|hy|hy
    · have hb := (exterior_oct x y).mpr (Or.inl hx)
      exact .trans _ _ _ (step ha hb (by unfold Adj; omega)) (outsideOctToAnchor hb)
    · have hb := (exterior_oct (x+1) y).mpr (Or.inr (Or.inl (by omega)))
      exact .trans _ _ _ (step ha hb (by unfold Adj; omega)) (outsideOctToAnchor hb)
    · have hb := (exterior_oct x y).mpr (Or.inr (Or.inr (Or.inl hy)))
      exact .trans _ _ _ (step ha hb (by unfold Adj; omega)) (outsideOctToAnchor hb)
    · have hb := (exterior_oct x (y+1)).mpr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
      exact .trans _ _ _ (step ha hb (by unfold Adj; omega)) (outsideOctToAnchor hb)

private lemma outsideConn : Connected outside := by
  intro x y hx hy
  exact .trans _ _ _ (outsideToAnchor hx) (.symm _ _ (outsideToAnchor hy))

private def flood (s : Finset Tile) (root : Tile) : ℕ → Finset Tile
  | 0 => {root}
  | n+1 => let prev := flood s root n
    prev ∪ s.filter (fun b => ∃ a ∈ prev, Adj a b)

private lemma flood_sound {s : Finset Tile} {root : Tile} (hr : root ∈ s) (n : ℕ)
    {b : Tile} (hb : b ∈ flood s root n) : b ∈ s ∧ Reach (s : Set Tile) root b := by
  induction n generalizing b with
  | zero =>
    rw [flood, Finset.mem_singleton] at hb
    subst b
    exact ⟨hr,.refl _⟩
  | succ n ih =>
    rw [flood, Finset.mem_union, Finset.mem_filter] at hb
    rcases hb with hb|⟨hb,a,ha,hedge⟩
    · exact ih hb
    · obtain ⟨ha, hpath⟩ := ih ha
      exact ⟨hb, .trans _ _ _ hpath (step ha hb hedge)⟩

private lemma finite_conn {s : Finset Tile} {root : Tile} {n : ℕ}
    (hr : root ∈ s) (h : flood s root n = s) : Connected (s : Set Tile) := by
  intro a b ha hb
  have hreach (a : Tile) (ha : a ∈ s) : Reach (s : Set Tile) root a :=
    (flood_sound hr n (h.symm ▸ ha)).2
  exact .trans _ _ _ (.symm _ _ (hreach a ha)) (hreach b hb)

private lemma includesCorona (a : Tile) (ha : a ∈ hole) (b : Tile) (h : Adj a b) :
    b ∈ hole ∨ b ∈ shell := by
  cases a <;> cases b <;>
    simp only [hole_oct, hole_square, shell_oct, shell_square, Adj, inside, onEdge,
      squareBand, corner] at ha h ⊢ <;> omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private lemma witness : Enclosing hole shell := by
  refine ⟨⟨octagon 0 0, by decide⟩, ⟨octagon (-1) 0, by decide⟩, by decide,
    finite_conn (root := octagon 0 0) (n := 9) (by decide) (by decide),
    finite_conn (root := octagon (-1) 0) (n := 12) (by decide) (by decide),
    outsideConn, includesCorona⟩

theorem counterexample : (20 : ℕ) ∈ sizes 37 := by
  exact ⟨hole, shell, by decide, by decide, witness⟩

theorem disproof : ¬ Conjecture := by
  intro h
  have impossible : 22 ≤ 20 := (h 37 (by decide)).2 counterexample
  omega

end Exley

#print axioms Exley.disproof
