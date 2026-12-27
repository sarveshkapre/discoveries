module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Grow a tree from one edge by choosing a uniformly random half-edge at each step and attaching a leaf at its incident vertex. There are constants ε and C greater than zero such that for each prescribed tree on n ≥ 2 vertices the probability of a common subtree of size at least n^(1−ε) is at most C n^(−ε). -/

noncomputable section

namespace PA

variable {α β : Type}

/-- Sum over list entries with repetitions. -/
def S (xs : List α) (f : α → ℝ) : ℝ := (xs.map f).sum

/-- A tip is a vertex. A fork adds the left tree as the first child of the right root. -/
inductive Tree where
  | tip
  | fork (s t : Tree)
  deriving DecidableEq

open PA.Tree

/-- Ordered child subtrees of the root. -/
@[simp] def kids : Tree → List Tree
  | tip => []
  | fork s t => s :: kids t

/-- Number of vertices. -/
@[simp] def sz : Tree → ℕ
  | tip => 1
  | fork s t => sz s + sz t

/-- Vertex count as a real number. -/
def w (t : Tree) : ℝ := sz t

/-- One-leaf extensions, repeated by incident half-edge count including the incoming one. -/
@[simp] def slots : Tree → List Tree
  | tip => [fork tip tip]
  | fork s t => fork tip (fork s t) ::
       ((slots s).map (fun u => fork u t) ++ (slots t).map (fun v => fork s v))

/-- Connected match of z vertices at the two roots with each child used at most once, in any order. -/
def Match : Tree → List Tree → ℕ → Prop
  | tip, _, z => z = 1
  | fork s t, ys, z => Match t ys z ∨
      ∃ l r u a b, ys = l ++ u :: r ∧ Match s (kids u) a ∧ Match t (l++r) b ∧ z = a+b

/-- Attach the listed child trees to the root. -/
def plant (t : Tree) (xs : List Tree) := xs.foldr fork t

/-- Rerootings with the outside branches carried in the second argument. -/
def roots : Tree → List Tree → List Tree
  | tip, xs => [plant tip xs]
  | fork s t, xs => roots s [plant t xs] ++ roots t (s::xs)

/-- Fringe trees rooted at proper descendants. -/
def proper : Tree → List Tree
  | tip => []
  | fork s t => (s :: proper s) ++ proper t

/-- All fringe trees including the full tree. -/
def fringes (t : Tree) := t :: proper t

/-- Some fringe on the growing side matches a rooting of the prescribed tree in z vertices. -/
def Common (t g : Tree) (z : ℕ) :=
  ∃ x ∈ fringes t, ∃ y ∈ roots g [], Match x (kids y) z

/-- Expected payoff after a given number of leaf additions to the sides of the seed edge. -/
def seed : ℕ → (Tree → Tree → ℝ) → ℝ
  | 0, F => F tip tip
  | n+1, F => seed n (fun a b =>
       (S (slots a) (fun u => F u b) + S (slots b) (F a)) / (2*n+2))

open Classical

/-- Indicator that a connected match reaches threshold x. -/
def hit (x : ℝ) (g a b : Tree) : ℝ :=
  if ∃ z : ℕ, Common (fork a b) g z ∧ x ≤ (z:ℝ) then 1 else 0

/-- Tail probability after growth to the size of the comparison tree. -/
def probability (g : Tree) (x : ℝ) := seed (sz g - 2) (hit x g)

theorem polynomial_gap :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ g : Tree, 2 ≤ sz g →
      probability g (w g ^ (1-ε)) ≤ C * w g ^ (-ε) := by
  sorry

end PA
