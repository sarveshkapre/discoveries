import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A binary strip with no locally constant neighbourhood

[OEIS A318062](https://oeis.org/A318062), R. H. Hardin, 2018.
The two cells in a row are stored left to right. An antidiagonal edge
joins the right cell of a row to the left cell of the next row.
We split the count according to the unequal neighbours still needed on the last row.
-/

open Finset

namespace UnequalStrip

abbrev Row := Bool × Bool

/-- Each cell has at most four neighbours. A mixed row already
supplies an unequal horizontal neighbour to each cell. Otherwise
the left cell sees both cells above and the left one below, and
the right cell sees the right one above and both cells below. -/
def validRow (p : Option Row) (r : Row) (q : Option Row) : Bool :=
  (r.1 != r.2) ||
    ((p.any (fun s => s.1 != r.1 || s.2 != r.1) || q.any (fun s => s.1 != r.1)) &&
     (p.any (fun s => s.2 != r.2) || q.any (fun s => s.1 != r.2 || s.2 != r.2)))

/-- Test the current row and every remaining row, down to the bottom edge. -/
def valid : (n : ℕ) → Option Row → Row → (Fin n → Row) → Bool
  | 0, p, r, _ => validRow p r none
  | n + 1, p, r, xs =>
    validRow p r (some (xs 0)) && valid n (some r) (xs 0) (Fin.tail xs)

/-- Hardin's count for height `n + 1`. The first bit must be zero. -/
def a : ℕ → ℤ
  | 0 => 0
  | n + 1 => (Fintype.card {xs : Fin (n + 1) → Row //
      (xs 0).1 = false ∧ valid n none (xs 0) (Fin.tail xs)} : ℤ)

private def completions (n : ℕ) (p : Option Row) (r : Row) : ℤ :=
  ∑ xs : Fin n → Row, if valid n p r xs then (1 : ℤ) else 0

private theorem splitRows (n : ℕ) (f : (Fin (n + 1) → Row) → ℤ) :
    ∑ xs, f xs = ∑ r : Row, ∑ ys : Fin n → Row, f (Fin.cons r ys) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Row)).sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem count_top (n : ℕ) :
    a (n + 1) = ∑ r : Row, if r.1 = false then completions n none r else 0 := by
  rw [a, Fintype.card_subtype, ← sum_boole, splitRows]
  simp only [Fin.cons_zero, Fin.tail_cons, completions, ite_and, sum_ite_irrel,
    sum_const_zero]

private theorem add_row (n : ℕ) (p : Option Row) (r : Row) :
    completions (n + 1) p r =
      ∑ q : Row, if validRow p r (some q) then completions n (some r) q else 0 := by
  unfold completions
  rw [splitRows]
  simp only [valid, Fin.cons_zero, Fin.tail_cons, Bool.and_eq_true, ite_and,
    sum_ite_irrel, sum_const_zero]


private inductive State
  | mixed | needBoth | needRight | satisfied

open State

private def state (p : Option Row) (r : Row) : State :=
  if r.1 != r.2 then mixed
  else if p.any (fun s => s.2 != r.2) then satisfied
  else if p.any (fun s => s.1 != r.1) then needRight
  else needBoth

private def terminal : State → ℤ
  | mixed | satisfied => 1
  | needBoth | needRight => 0

private def step (v : State → ℤ) : State → ℤ
  | mixed => 2 * v mixed + v needRight + v satisfied
  | needBoth => v mixed + v satisfied
  | needRight => 2 * v mixed + v satisfied
  | satisfied => 2 * v mixed + v needBoth + v satisfied

/-- Enumerating the possible neighbouring rows proves both the bottom
condition and the transition for any assigned continuation weights. -/
private theorem local_count (p : Option Row) (r : Row) (v : State → ℤ) :
    (if validRow p r none then (1 : ℤ) else 0) = terminal (state p r) ∧
    (∑ q : Row, if validRow p r (some q) then v (state (some r) q) else 0) =
      step v (state p r) := by
  obtain ⟨l, r⟩ := r
  rcases p with _ | ⟨a, b⟩
  · cases l <;> cases r <;>
      simp [Fintype.sum_prod_type, state, terminal, step, validRow] <;> ring
  · cases a <;> cases b <;> cases l <;> cases r <;>
      simp [Fintype.sum_prod_type, state, terminal, step, validRow] <;> ring

private def v : ℕ → State → ℤ
  | 0 => terminal
  | n + 1 => step (v n)

private theorem count_eq (n : ℕ) (p : Option Row) (r : Row) :
    completions n p r = v n (state p r) := by
  induction n generalizing p r with
  | zero => simpa [completions, valid, v] using! (local_count p r terminal).1
  | succ n ih =>
    rw [add_row]
    simp_rw [ih]
    exact (local_count p r (v n)).2

private theorem top (n : ℕ) : a (n + 1) = v n mixed + v n needBoth := by
  rw [count_top, Fintype.sum_prod_type]
  simp [count_eq, state]

private theorem annihilate (n : ℕ) (s : State) :
    v (n + 4) s = 3 * v (n + 3) s + 3 * v (n + 2) s - v (n + 1) s - v n s := by
  induction n generalizing s with
  | zero => cases s <;> norm_num [v, step, terminal]
  | succ n ih =>
    change step (v (n + 4)) s =
      3 * step (v (n + 3)) s + 3 * step (v (n + 2)) s - step (v (n + 1)) s - step (v n) s
    cases s <;> simp only [step, ih] <;> ring

theorem initial : a 1 = 1 ∧ a 2 = 5 ∧ a 3 = 18 ∧ a 4 = 67 := by
  norm_num [top 0, top 1, top 2, top 3, v, step, terminal]

/-- Hardin's empirical recurrence from the first possible index, 5. -/
theorem recurrence (n : ℕ) :
    a (n + 5) = 3 * a (n + 4) + 3 * a (n + 3) - a (n + 2) - a (n + 1) := by
  simp only [top, annihilate n]
  ring

end UnequalStrip
