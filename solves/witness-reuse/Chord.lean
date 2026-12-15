import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
A walk-level derivation of the down-step identity in Clément Chardine's
recaman-growth/OPEN.md, including the converse, for arbitrary finite intervals.
-/
namespace WitnessDescent
open Finset

def UnitWalk (u : ℕ → ℤ) (N : ℕ) : Prop :=
  ∀ i < N, u (i+1) = u i + 1 ∨ u (i+1) = u i - 1

def Witness (u : ℕ → ℤ) (s t : ℕ) : Prop :=
  s < t ∧ u t = u s + 1 ∧ ∑ i ∈ Ico s t, (u i - u s) = -1

def downs (u : ℕ → ℤ) (s t : ℕ) : Finset ℕ :=
  (Ico s t).filter fun i => u (i+1) = u i - 1

def potential (r x : ℤ) : ℤ := (x-r)*(x-r-1)

theorem area {N : ℕ} {u : ℕ → ℤ} (h : UnitWalk u N)
    {s t : ℕ} (hst : s ≤ t) (ht : t ≤ N) (r : ℤ) :
    2 * (∑ i ∈ Ico s t, (u i - r)) =
    potential r (u t) - potential r (u s) +
    2 * ∑ i ∈ downs u s t, (2 * (u i - r) - 1) := by
  rw [← sum_Ico_sub (fun i => potential r (u i)) hst, downs, sum_filter,
      mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro i hi
  rcases h i (lt_of_lt_of_le (mem_Ico.mp hi).2 ht) with he | he
  · rw [if_neg (show u (i+1) ≠ u i - 1 by omega), he]
    unfold potential
    ring
  · rw [if_pos he, he]
    unfold potential
    ring

theorem chord_iff {N : ℕ} {u : ℕ → ℤ} (h : UnitWalk u N)
    {s t : ℕ} (hst : s < t) (ht : t ≤ N) (hend : u t = u s + 1) :
    Witness u s t ↔
      2 * (∑ i ∈ downs u s t, (u i - u s)) + 1 = ((downs u s t).card : ℤ) := by
  have H := area h hst.le ht (u s)
  rw [hend, sum_sub_distrib (s := downs u s t), ← mul_sum, sum_const, nsmul_eq_mul] at H
  simp only [potential, add_sub_cancel_left, sub_self, mul_zero, zero_mul, zero_add, mul_one] at H
  simp only [Witness, hst, hend, true_and]
  omega

theorem odd_down_count {N : ℕ} {u : ℕ → ℤ} (h : UnitWalk u N)
    {s t : ℕ} (ht : t ≤ N) (hw : Witness u s t) :
    ∃ k : ℕ, (downs u s t).card = 2*k+1 ∧
        (∑ i ∈ downs u s t, (u i - u s)) = (k : ℤ) := by
  have he := (chord_iff h hw.1 ht hw.2.1).mp hw
  exact ⟨(downs u s t).card / 2, by omega, by omega⟩
end WitnessDescent

#print axioms WitnessDescent.chord_iff
#print axioms WitnessDescent.odd_down_count
