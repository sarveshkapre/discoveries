import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Peter Bala's recurrence for the unsigned staircase sums

Use the corrected finite sum in [OEIS A062747](https://oeis.org/A062747).
Adding adjacent sums cancels all but one term. Its factorial quotient
then gives the order-two recurrence without guessing an annihilator.
-/

open Finset
open scoped Nat

namespace Staircase

/-- The ternary Fuss–Catalan number, regarded as a rational number. -/
def ternary (n : ℕ) : ℚ :=
  (Nat.choose (3 * n) n : ℚ) / (2 * n + 1)

/-- Lang's sequence in the alternating sum form corrected on 26 March 2020.
The index `k` here is `n - j` in the entry. -/
def a (n : ℕ) : ℚ :=
  2 * (∑ k ∈ range (n + 1), (-1 : ℚ) ^ (n - k) * ternary k * 4 ^ k) - (-1) ^ n

private theorem ternary_factorial (n : ℕ) :
    ternary n = ((3 * n)! : ℚ) / ((n ! : ℚ) * (2 * n + 1)!) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 3 * n by omega)
  rw [show 3 * n - n = 2 * n by omega] at h
  unfold ternary
  rw [← h, Nat.factorial_succ]
  push_cast
  have h₁ : (n ! : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have h₂ : ((2 * n)! : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp

private theorem ternary_step (n : ℕ) :
    (n + 1 : ℚ) * (2 * n + 3) * (4 * ternary (n + 1)) =
    6 * (3 * n + 2) * (3 * n + 1) * ternary n := by
  rw [ternary_factorial, ternary_factorial,
    show 3 * (n + 1) = 3 * n + 3 by omega,
    show 2 * (n + 1) + 1 = 2 * n + 3 by omega]
  simp only [Nat.factorial_succ]
  push_cast
  have hn : (n ! : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  have hd : ((2 * n)! : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  field_simp
  ring

/-- The cancellation that reduces the problem to a first-order ratio. -/
theorem adjacent (n : ℕ) :
    a (n + 1) + a n = 2 * ternary (n + 1) * 4 ^ (n + 1) := by
  have cancel : (∑ k ∈ range (n + 1), (-1 : ℚ) ^ (n + 1 - k) * ternary k * 4 ^ k) =
      -(∑ k ∈ range (n + 1), (-1 : ℚ) ^ (n - k) * ternary k * 4 ^ k) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.mp hk
    rw [show n + 1 - k = n - k + 1 by omega, pow_succ]
    ring
  unfold a
  rw [sum_range_succ, cancel, Nat.sub_self, pow_zero, pow_succ (-1 : ℚ) n]
  ring

theorem initial : a 0 = 1 ∧ a 1 = 7 := by
  norm_num [a, ternary, sum_range_succ, Nat.choose]

/-- The same sequence arises by evaluating the row polynomials from A062746 at
`x = -1`. Here `row n x` is the value of row polynomial `n` at `x`. -/
theorem at_neg_one (row : ℕ → ℚ → ℚ) (h₀ : row 0 (-1) = 1)
    (h : ∀ (n : ℕ) (x : ℚ), x * row (n + 1) x =
      row n x - ternary (n + 1) * (1 - x) ^ (2 * (n + 1) + 1)) (n : ℕ) :
    row n (-1) = a n := by
  induction n with
  | zero => exact h₀.trans initial.1.symm
  | succ n ih =>
    have step := h n (-1)
    rw [ih, pow_succ, pow_mul, show ((1 : ℚ) - -1) = 2 by norm_num,
      show (2 : ℚ) ^ 2 = 4 by norm_num] at step
    linear_combination -step - adjacent n

/-- Bala's recurrence at every index `m = n + 2`. -/
theorem recurrence (n : ℕ) :
    (n + 2 : ℚ) * (2 * (n + 2) + 1) * a (n + 2) =
      (4 * (n + 2) - 3) * (13 * (n + 2) - 4) * a (n + 1) +
      6 * (3 * (n + 2) - 1) * (3 * (n + 2) - 2) * a n := by
  have h := ternary_step (n + 1)
  push_cast at h
  have step := adjacent (n + 1)
  rw [pow_succ (4 : ℚ) (n + 1)] at step
  linear_combination
    ((n : ℚ) + 2) * (2 * (n + 2) + 1) * step -
    (6 * (3 * ((n : ℚ) + 2) - 1) * (3 * (n + 2) - 2)) * adjacent n +
    (2 * (4 : ℚ) ^ (n + 1)) * h

end Staircase
