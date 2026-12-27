module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
Choose a root path. Let X_i count leaf children outside the path.
F_i(n) counts the closed walks of length 2n in the forward component
starting at the ith vertex. The walks decompose at the first return,
with c standing for all other side branches. Index 0 is the first
internal vertex. For clarity only the first m vertices are constrained.
-/
namespace TreePath
open Finset
abbrev Profile := ℕ → ℕ → ℕ

structure Along (m : ℕ) (X : ℕ → ℕ) (F c : Profile) : Prop where
  base : ∀ i ≤ m, F i 0 = 1
  split : ∀ i < m, ∀ n,
    F i (n+1) = X i * F i n +
      ∑ j ∈ range (n+1), (c i j + F (i+1) j) * F i (n-j)

variable {m r : ℕ} {X Y : ℕ → ℕ} {F G c : Profile}
variable (f : Along m X F c) (g : Along m Y G c)
include f g

lemma first (i : ℕ) (h : i < m) (e : F i 1 = G i 1) : X i = Y i := by
  rw [f.split i h 0, g.split i h 0] at e
  simp [f.base i h.le, g.base i h.le, f.base (i+1) h, g.base (i+1) h] at e
  exact e

theorem descend (i : ℕ) (h : i < m)
    (e : ∀ k ≤ r+1, F i k = G i k) :
    ∀ k ≤ r, F (i+1) k = G (i+1) k := by
  have same := first f g i h (e 1 (by omega))
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro kbd
    have eu := e (k+1) (by omega)
    rw [f.split i h k, g.split i h k, sum_range_succ, sum_range_succ] at eu
    have eqs :
        ∑ j ∈ range k, (c i j + F (i+1) j) * F i (k-j) =
        ∑ j ∈ range k, (c i j + G (i+1) j) * G i (k-j) := by
      refine sum_congr rfl (fun j hj => ?_)
      rw [ih j (mem_range.mp hj) (by have := mem_range.mp hj; omega), e (k-j) (by omega)]
    rw [eqs,same,e k (by omega),Nat.sub_self,f.base i h.le,g.base i h.le] at eu
    simpa using eu

theorem decode (i : ℕ) (hi : i+r ≤ m)
    (h : ∀ k ≤ r, F i k = G i k) :
    ∀ j < r, X (i+j) = Y (i+j) := by
  induction r generalizing i with
  | zero => simp
  | succ r ih =>
    intro j hJ
    cases j with
    | zero => exact first f g i (by omega) (h 1 (by omega))
    | succ j =>
      have hd := descend (r:=r) f g i (by omega) h
      rw [show i+j.succ=i+1+j by omega]
      exact ih (i+1) (by omega) hd j (by omega)

/-- Even the unconstrained forward boundary at depth m can change. -/
theorem unique_packet (h : ∀ k ≤ m, F 0 k = G 0 k) :
    ∀ j < m, X j = Y j := by
  simpa using decode f g 0 (r:=m) (by omega) h
end TreePath
