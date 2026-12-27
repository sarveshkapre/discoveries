import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Six-letter windows in Hardin's ternary words

[OEIS A249227](https://oeis.org/A249227), R. H. Hardin, 2014.
For a fixed five-letter tail, precisely one initial letter gives a forbidden
window. Every longer valid word can therefore be extended in two ways.
-/

open Finset

namespace TernaryWindows

abbrev Digit := Fin 3

def total (w : Fin 6 → Digit) : ℕ := ∑ i, (w i).val

/-- Twice the pair sum equals the remaining sum exactly when three
times the pair sum equals the total. The positions must be distinct. -/
def good (w : Fin 6 → Digit) : Bool :=
  decide (∀ i j, i < j → 3 * ((w i).val + (w j).val) ≠ total w)

set_option maxHeartbeats 2000000 in
/-- The only finite check in the local criterion covers the 3^6 windows. -/
theorem good_iff (w : Fin 6 → Digit) : good w = true ↔ total w % 3 ≠ 0 := by
  have check : ∀ a b c d e f : Digit,
      good ![a, b, c, d, e, f] = true ↔ total ![a, b, c, d, e, f] % 3 ≠ 0 := by
    decide +kernel
  have eta : w = ![w 0, w 1, w 2, w 3, w 4, w 5] := by
    funext i
    fin_cases i <;> rfl
  rw [eta]
  exact check _ _ _ _ _ _

private def firstFive {n : ℕ} (xs : Fin (n + 5) → Digit) (i : Fin 5) : Digit :=
  xs ⟨i.val, by omega⟩

/-- A word of length n+5 contains n windows, including the two end windows. -/
def valid : (n : ℕ) → (Fin (n + 5) → Digit) → Bool
  | 0, _ => true
  | n + 1, xs =>
    good (Fin.cons (xs 0) (firstFive (Fin.tail xs))) && valid n (Fin.tail xs)

/-- Hardin starts at n = 1. The auxiliary value at zero counts all words of length five. -/
def a (n : ℕ) : ℕ := Fintype.card {xs : Fin (n + 5) → Digit // valid n xs}

private theorem two_choices (tail : Fin 5 → Digit) :
    (∑ d : Digit, if good (Fin.cons d tail) then 1 else 0) = (2 : ℕ) := by
  have h (d : Digit) : good (Fin.cons d tail) = true ↔
      (d.val + ∑ i, (tail i).val) % 3 ≠ 0 := by
    rw [good_iff, total, Fin.sum_univ_succ]
    simp
  simp only [Fin.sum_univ_three, h]
  change (if (0 + ∑ i, (tail i).val) % 3 ≠ 0 then 1 else 0) +
    (if (1 + ∑ i, (tail i).val) % 3 ≠ 0 then 1 else 0) +
    (if (2 + ∑ i, (tail i).val) % 3 ≠ 0 then 1 else 0) = (2 : ℕ)
  split_ifs <;> omega

/-- Prepend a digit and check only the newly created window. -/
theorem recurrence (n : ℕ) : a (n + 1) = 2 * a n := by
  simp only [a, Fintype.card_subtype, card_filter]
  rw [← (Fin.consEquiv (fun _ : Fin (n + 5 + 1) => Digit)).sum_comp,
    Fintype.sum_prod_type, sum_comm, mul_sum]
  refine sum_congr rfl fun xs _ => ?_
  change (∑ d : Digit, if valid (n + 1) (Fin.cons d xs) then 1 else 0) = _
  simp only [valid, Fin.cons_zero, Fin.tail_cons, Bool.and_eq_true]
  by_cases hx : valid n xs = true
  · simpa [hx] using two_choices (firstFive xs)
  · simp [hx]

theorem closed_form (n : ℕ) : a n = 243 * 2 ^ n := by
  induction n with
  | zero =>
    rw [a, Fintype.card_subtype, card_filter]
    simp [valid, Digit]
  | succ n ih =>
    rw [recurrence, ih, pow_succ]
    ring

end TernaryWindows
