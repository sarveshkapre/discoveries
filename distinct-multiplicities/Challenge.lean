module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.Finset.Insert

@[expose] public section

/-! Removing the ones and decreasing every larger part by one splits the constraint on the sum of distinct multiplicities into two alternatives. For a partition of n + m with statistic m, repetition of the number of ones is impossible for m > n. At equality it forces the all-twos partition. -/

namespace MultiplicityLaw

/-- Size of the partition with entries giving multiplicities of 1, 2, and so on. -/
def size : List ℕ → ℕ
  | [] => 0
  | y :: u => y + u.sum + size u

/-- All multiplicities, including zero for absent parts. -/
def vals : List ℕ → Finset ℕ
  | [] => {0}
  | y :: u => insert y (vals u)

/-- Sum of the distinct multiplicities. -/
def kept (u : List ℕ) := ∑ r ∈ vals u, r

/-- Excess of the number of parts over the sum of distinct multiplicities. -/
def defect (u : List ℕ) := u.sum - kept u
/-- Size after the shift plus the correction for repeated multiplicities. -/
def adjusted (u : List ℕ) := size u + defect u

theorem split_shift (n m y : ℕ) (u : List ℕ) :
    (size (y :: u) = n + m ∧ kept (y :: u) = m) ↔
    ((y ∉ vals u ∧ y + kept u = m ∧ adjusted u = n) ∨
     (y ∈ vals u ∧ kept u = m ∧ adjusted u + y = n)) := by
  sorry

theorem strict_side (n m y : ℕ) (u : List ℕ)
    (hit : size (y :: u) = n + m ∧ kept (y :: u) = m)
    (hm : n < m) : y ∉ vals u := by
  sorry

theorem all_twos (n y : ℕ) (u : List ℕ)
    (hit : size (y :: u) = n + n ∧ kept (y :: u) = n)
    (hy : y ∈ vals u) :
    y = 0 ∧ u.sum = n ∧ u.tail.sum = 0 := by
  sorry

end MultiplicityLaw
