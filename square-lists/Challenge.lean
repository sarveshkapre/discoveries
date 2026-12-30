module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Packing and counting squares

Which lists of positive side lengths fit in the unit square? Up to total area
14/25 the first two sides and the next three decide. Boundary contact is allowed.

For integer tilings, count distinct sorted size lists, including the unit tiles.
The first stable column for side n ≥ 7 is ⌊n²/2⌋ + 3. The comparison one
column earlier is strict and its gap equals one from n = 12 onwards.
-/

namespace SquareLists.ContinuousPacking
noncomputable section
variable {l : ℕ}

/-- A choice of lower left corner in the real plane for each of l labelled squares. -/
abbrev Corners (l : ℕ) := Fin l → ℝ × ℝ

/-- Every square lies in the closed unit square and distinct interiors are disjoint. -/
def placed (s : Fin l → ℝ) (p : Corners l) : Prop :=
  (∀ i, 0 ≤ (p i).1 ∧ 0 ≤ (p i).2 ∧ (p i).1+s i ≤ 1 ∧ (p i).2+s i ≤ 1) ∧
  ∀ ⦃i j⦄, i < j →
    (p i).1+s i ≤ (p j).1 ∨ (p j).1+s j ≤ (p i).1 ∨
    (p i).2+s i ≤ (p j).2 ∨ (p j).2+s j ≤ (p i).2

/-- An axis-parallel placement exists. -/
def fitsUnit (s : Fin l → ℝ) := ∃ p : Corners l, placed s p

/-- The largest two and the third through fifth sides each sum to at most one. A missing group gives no condition. -/
def test (xs : List ℝ) : Prop :=
  (∀ a x ys, xs = a :: x :: ys → a+x ≤ 1) ∧
  (∀ a x b y c zs, xs = a :: x :: b :: y :: c :: zs → b+y+c ≤ 1)

theorem criterion {s : Fin l → ℝ} (hs : Antitone s)
    (hp : ∀ i, 0 < s i) (ha : 25*(∑ i, s i^2) ≤ 14) :
    fitsUnit s ↔ test (List.ofFn s) := by
  sorry

end

end SquareLists.ContinuousPacking

namespace SquareLists

/-- An integer square given by its side length and the coordinates of its lower left corner. -/
structure Tile where
  side : ℕ
  x : ℕ
  y : ℕ

/-- The square fits inside the indicated rectangle with corner at the origin. -/
def inside (w h : ℕ) (s : Tile) : Prop := s.x + s.side ≤ w ∧ s.y + s.side ≤ h

/-- At least one coordinate separates the interiors of the two squares. -/
def separate (s t : Tile) : Prop :=
  s.x + s.side ≤ t.x ∨ t.x + t.side ≤ s.x ∨
  s.y + s.side ≤ t.y ∨ t.y + t.side ≤ s.y

/-- Sum of the tile areas minus the number of tiles. -/
def deficit : List ℕ → ℤ
  | [] => 0
  | x :: xs => (x : ℤ)^2 - 1 + deficit xs

/-- Decreasing in the weak sense, these lists of sides at least two partition D into weights s² − 1. -/
def parts (D : ℤ) : Set (List ℕ) :=
  {xs | xs.Pairwise (· ≥ ·) ∧ (∀ x ∈ xs, 2 ≤ x) ∧ deficit xs = D}

/-- Number of such partitions, with no placement condition. -/
noncomputable def P (D : ℤ) := (parts D).ncard

lemma finite_parts (D : ℤ) : (parts D).Finite := by
  sorry

end SquareLists

namespace SquareLists.Grid
open Finset

/-- A unit cell indexed by its lower left corner. -/
abbrev Cell := ℕ × ℕ

/-- All unit cells in the n by n square. -/
def board (n : ℕ) : Finset Cell := range n ×ˢ range n

/-- Unit cells covered by the given integer tile. -/
def cells (t : Tile) : Finset Cell :=
  Ico t.x (t.x+t.side) ×ˢ Ico t.y (t.y+t.side)

/-- Union of the cells covered by the list of tiles. -/
def covered : List Tile → Finset Cell
  | [] => ∅
  | t::ts => cells t ∪ covered ts

/-- The sorted positive side lists of all full tilings of the n by n square by k squares. Each size list counts once. -/
def full (n k : ℕ) : Set (List ℕ) :=
  {xs | xs.Pairwise (· ≥ ·) ∧ (∀ t ∈ xs, 1 ≤ t) ∧ xs.length = k ∧
    ∃ ts : List Tile, ts.map Tile.side = xs ∧ (∀ t ∈ ts, inside n n t) ∧
      ts.Pairwise separate ∧ covered ts = board n}

theorem tiling_stability {n k : ℕ} (hn : 7 ≤ n) (hk : n^2/2+3 ≤ k) :
    (full n k).ncard = (full (n-1) (k+1-2*n)).ncard ∧
    (full n k).ncard = P ((n:ℤ)^2-k) := by
  sorry

theorem tiling_sharp {n : ℕ} (hn : 7 ≤ n) :
    (full (n-1) (n^2/2+3-2*n)).ncard < (full n (n^2/2+2)).ncard := by
  sorry

theorem tiling_jump {n : ℕ} (hn : 12 ≤ n) :
    (full n (n^2/2+2)).ncard = (full (n-1) (n^2/2+3-2*n)).ncard + 1 := by
  sorry

end SquareLists.Grid
