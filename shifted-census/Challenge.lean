module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring

@[expose] public section

/-! For a strict partition, the number of ways to add k boxes for every k determines the partition without its size. A second theorem recovers it from the unlabelled tree of extensions through depth 5m if all its parts are at most m. -/

namespace Shift

/-- Row lengths minus one, listed from shortest to longest. -/
abbrev Word := List ℕ

/-- Every actual row length is at most m. -/
def Small (m : ℕ) (w : Word) : Prop := ∀ x ∈ w, x < m

/-- Strict increase of the encoded row lengths. -/
def Good (w : Word) : Prop := w.Pairwise (· < ·)

instance instDecidableGood (v : Word) : Decidable (Good v) := by unfold Good; infer_instance

/-- Single row increments before testing strictness. -/
def bumps : Word → List Word
  | [] => []
  | a::t => ((a+1)::t) :: (bumps t).map (List.cons a)

/-- Children in the growth tree, including addition of a row of length one when legal. -/
def kids (v : Word) : List Word :=
  ((0::v)::bumps v).filter (fun u => decide (Good u))

/-- Endpoints after k additions, with one copy per path. -/
def layer : ℕ → Word → List Word
  | 0, v => [v]
  | k+1, v => (kids v).flatMap (layer k)

/-- Number of extension paths at the given rank. -/
def census (v : Word) (k : ℕ) := (layer k v).length

/-- Isomorphism through a given depth, permuting children independently at each vertex. -/
def Twin : ℕ → Word → Word → Prop
  | 0, _, _ => True
  | n+1, u, v => ∃ l, l.Perm (kids v) ∧ List.Forall₂ (Twin n) (kids u) l

variable {m : ℕ} {u v : Word}

theorem shifted_census (gu : Good u) (gv : Good v)
    (hc : ∀ n, census u n = census v n) : u = v := by
  sorry

theorem linear_depth (gu : Good u) (gv : Good v) (su : Small m u) (sv : Small m v)
    (h : Twin (5*m) u v) : u = v := by
  sorry

end Shift
