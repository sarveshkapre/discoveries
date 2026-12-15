import Mathlib

/-! All offsets are arbitrary.  Coordinate one has width R ≤ S.
Index i starts from the right-hand end for lo, from the left for hi.
Using opposite orders is what makes the compensating step visible. -/
namespace RankBox
open Finset

def lo (A B m : ℤ) (n i : ℕ) : ℤ :=
  min m (min (A + n - i) (B + i))

def hi (A B m : ℤ) (R S n i : ℕ) : ℤ :=
  min m (min (A + R - i) (B + S - n + i))

def front (A B m : ℤ) (R S n : ℕ) : ℤ :=
  ((n:ℤ) + 1) + (∑ i ∈ range (n+1), lo A B m n i) +
    ∑ i ∈ range (n+1), hi A B m R S n i

lemma exchange (a b c d m : ℤ) (h : c - d < a - b) (hd : b ≤ d-1) :
    min m (min a b) + min m (min c d) ≤
    min m (min a (b+1)) + min m (min c (d-1)) := by
  by_cases hc : d ≤ c
  · by_cases hm : d ≤ m
    · have x : min m (min a b) = b := by simp [min_eq_right (show b ≤ a by omega),min_eq_right (show b ≤ m by omega)]
      have y : min m (min a (b+1)) = b+1 := by
        rw [min_eq_right (show b+1 ≤ a by omega),min_eq_right (by omega)]
      rw [x,y,min_eq_right hc,min_eq_right (show d-1 ≤ c by omega),min_eq_right hm,
        min_eq_right (show d-1 ≤ m by omega)]
      omega
    · have s : min m (min c d) = min m (min c (d-1)) := by
        rw [min_eq_right hc,min_eq_right (show d-1 ≤ c by omega),
          min_eq_left (show m ≤ d by omega),min_eq_left (by omega)]
      rw [s]
      exact add_le_add_left (min_le_min le_rfl (min_le_min le_rfl (by omega))) _
  · rw [min_eq_left (show c ≤ d by omega),min_eq_left (show c ≤ d-1 by omega)]
    exact add_le_add_left (min_le_min le_rfl (min_le_min le_rfl (by omega))) _

lemma paired (A B m : ℤ) (R S n i : ℕ) (hs : R ≤ S) (hn : n < R) :
    lo A B m n i + hi A B m R S n (i+1) ≤
    lo A B m (n+1) (i+1) + hi A B m R S (n+1) (i+1) := by
  have h := exchange (A + n - i) (B + i) (A + R - (i+1:ℕ)) (B + S - n + (i+1:ℕ)) m
    (by omega) (by omega)
  unfold lo hi
  convert h using 4 <;> omega

theorem front_step (A B m : ℤ) (R S n : ℕ)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hm : 0 ≤ m) (hs : R ≤ S) (hn : n < R) :
    front A B m R S n ≤ front A B m R S (n+1) := by
  have h := sum_le_sum (s := range n) (fun i _ => paired A B m R S n i hs hn)
  rw [sum_add_distrib,sum_add_distrib] at h
  have h₀ : 0 ≤ lo A B m (n+1) 0 := by unfold lo; repeat first | apply le_min | omega
  have h₁ : lo A B m n n ≤ lo A B m (n+1) (n+1) := by
    unfold lo
    exact min_le_min le_rfl (min_le_min (by omega) (by omega))
  have h₂ : 0 ≤ hi A B m R S (n+1) (n+1) := by
    unfold hi
    repeat first | apply le_min | omega
  have h₃ : hi A B m R S n 0 ≤ hi A B m R S (n+1) 0 + 1 := by
    unfold hi
    simp only [min_def]
    split_ifs <;> omega
  unfold front
  rw [sum_range_succ (lo A B m n),sum_range_succ' (hi A B m R S n),
    sum_range_succ (lo A B m (n+1)),sum_range_succ' (lo A B m (n+1)),
    sum_range_succ (hi A B m R S (n+1)),sum_range_succ' (hi A B m R S (n+1))]
  omega

#print axioms front_step
end RankBox
