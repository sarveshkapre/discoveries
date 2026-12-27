import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Finset.Insert

/-! Multiplicity coordinates in ascending order of part size. Trailing zeros
are harmless. The first entry counts ones. This file proves the exact split
in Lemma 1 and identifies every exceptional partition on the diagonal. -/
namespace MultiplicityLaw

def size : List ℕ → ℕ
  | [] => 0
  | y :: u => y + u.sum + size u

def vals : List ℕ → Finset ℕ
  | [] => {0}
  | y :: u => insert y (vals u)

def kept (u : List ℕ) := ∑ r ∈ vals u, r

def defect (u : List ℕ) := u.sum - kept u
def adjusted (u : List ℕ) := size u + defect u

lemma zero_mem (u : List ℕ) : 0 ∈ vals u := by
  induction u with
  | nil => simp [vals]
  | cons y u h => simp [vals, h]

theorem kept_cons (y : ℕ) (u : List ℕ) :
    kept (y :: u) = if y ∈ vals u then kept u else y + kept u := by
  unfold kept
  rw [vals]
  split
  · rename_i h
    rw [Finset.insert_eq_of_mem h]
  · rename_i h
    rw [Finset.sum_insert h]

theorem bounds (u : List ℕ) : kept u ≤ u.sum ∧ u.sum ≤ size u := by
  induction u with
  | nil => simp [kept, vals, size]
  | cons y u h =>
    rw [kept_cons, size, List.sum_cons]
    split <;> omega

theorem split_shift (n m y : ℕ) (u : List ℕ) :
    (size (y :: u) = n + m ∧ kept (y :: u) = m) ↔
    ((y ∉ vals u ∧ y + kept u = m ∧ adjusted u = n) ∨
     (y ∈ vals u ∧ kept u = m ∧ adjusted u + y = n)) := by
  have h := bounds u
  rw [size, kept_cons]
  unfold adjusted defect
  by_cases hy : y ∈ vals u
  · simp only [hy, if_true, not_true_eq_false, false_and, false_or, true_and]
    omega
  · simp only [hy, if_false, not_false_eq_true, false_and, or_false, true_and]
    omega

theorem strict_side (n m y : ℕ) (u : List ℕ)
    (hit : size (y :: u) = n + m ∧ kept (y :: u) = m)
    (hm : n < m) : y ∉ vals u := by
  have h := bounds u
  rcases (split_shift n m y u).mp hit with h₁|h₂
  · exact h₁.1
  · unfold adjusted at h₂
    omega

theorem all_twos (n y : ℕ) (u : List ℕ)
    (hit : size (y :: u) = n + n ∧ kept (y :: u) = n)
    (hy : y ∈ vals u) :
    y = 0 ∧ u.sum = n ∧ u.tail.sum = 0 := by
  have h := bounds u
  rcases (split_shift n n y u).mp hit with h₁|h₂
  · exact (h₁.1 hy).elim
  unfold adjusted at h₂
  have hS : size u = u.sum := by omega
  refine ⟨by omega, by omega, ?_⟩
  cases u with
  | nil => rfl
  | cons a u =>
    have h' := bounds u
    rw [size, List.sum_cons] at hS
    rw [List.tail_cons]
    omega

#print axioms split_shift
#print axioms strict_side
#print axioms all_twos
end MultiplicityLaw
