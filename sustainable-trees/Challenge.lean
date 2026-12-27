module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-! A first-return convolution on a path recovers the first m leaf counts from the first m + 1 root coefficients when the side contributions agree. For two digit recursions at possibly different positive scales, opposite weak response comparisons force agreement of the first m integer digits under explicit remainder bounds. -/

noncomputable section

namespace TreePath

open Finset
/-- Counts indexed by path position and half-length. -/
abbrev Profile := ℕ → ℕ → ℕ

/-- The first-return recurrence with leaf counts X and side contributions c. -/
structure Along (m : ℕ) (X : ℕ → ℕ) (F c : Profile) : Prop where
  base : ∀ i ≤ m, F i 0 = 1
  split : ∀ i < m, ∀ n,
    F i (n+1) = X i * F i n +
      ∑ j ∈ range (n+1), (c i j + F (i+1) j) * F i (n-j)

variable {m r : ℕ} {X Y : ℕ → ℕ} {F G c : Profile}
variable (f : Along m X F c) (g : Along m Y G c)
include f g

theorem unique_packet (h : ∀ k ≤ m, F 0 k = G 0 k) :
    ∀ j < m, X j = Y j := by
  sorry

end TreePath

namespace TreeDigits

variable {L : ℝ}

/-- Nonnegative remainders in the response recursion with natural digits f at scale L. -/
structure Digits (L : ℝ) (f : ℕ → ℕ) (z : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 ≤ z i
  step : ∀ i, L^2*z i = L*f i + z (i+1)

variable {f g : ℕ → ℕ} {z t : ℕ → ℝ}

theorem common {L' : ℝ} {z' t' : ℕ → ℝ} {m : ℕ}
    (a : Digits L f z) (b : Digits L g t) (l : 0 < L)
    (a' : Digits L' g t') (b' : Digits L' f z') (l' : 0 < L')
    (za : t 0 ≤ z 0) (tb : z' 0 ≤ t' 0)
    (small : ∀ i < m, z (i+1) < L) (small' : ∀ i < m, t' (i+1) < L') :
    ∀ i < m, f i = g i := by
  sorry

end TreeDigits
