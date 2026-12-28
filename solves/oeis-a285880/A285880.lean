import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Dominating sets of triangular stacked prisms

This proves Andrew Howroyd's empirical recurrence in
[OEIS A285880](https://oeis.org/A285880). Each layer is a triangle.
A nonempty layer dominates itself. An empty layer must be covered
coordinate by coordinate by the two neighbouring layers.
-/

open Finset

namespace TriangularPrism

abbrev Row := Bool × Bool × Bool

def emptyRow : Row := (false, false, false)

/-- The closed neighbourhood of a vertex in the middle triangle comprises
its own layer and the corresponding vertex in each adjacent layer.
A missing end layer contributes no selected vertices. -/
def validRow (p r q : Row) : Bool :=
  (r.1 || r.2.1 || r.2.2) ||
    ((p.1 || q.1) && (p.2.1 || q.2.1) && (p.2.2 || q.2.2))

/-- Test the current row and every remaining row, down to the bottom edge. -/
def valid : (n : ℕ) → Row → Row → (Fin n → Row) → Bool
  | 0, p, r, _ => validRow p r emptyRow
  | n + 1, p, r, xs =>
    validRow p r (xs 0) && valid n r (xs 0) (Fin.tail xs)

/-- Number of dominating vertex subsets. A Boolean triple gives the
membership bits in a triangular layer, with a single subset at height zero. -/
def a : ℕ → ℤ
  | 0 => 1
  | n + 1 => (Fintype.card {xs : Fin (n + 1) → Row //
      valid n emptyRow (xs 0) (Fin.tail xs)} : ℤ)

private def completions (n : ℕ) (p r : Row) : ℤ :=
  ∑ xs : Fin n → Row, if valid n p r xs then (1 : ℤ) else 0

private theorem splitRows (n : ℕ) (f : (Fin (n + 1) → Row) → ℤ) :
    ∑ xs, f xs = ∑ r : Row, ∑ ys : Fin n → Row, f (Fin.cons r ys) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Row)).sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem count_top (n : ℕ) : a (n + 1) = ∑ r, completions n emptyRow r := by
  rw [a, Fintype.card_subtype, ← sum_boole, splitRows]
  simp only [Fin.cons_zero, Fin.tail_cons, completions]

private theorem add_row (n : ℕ) (p r : Row) :
    completions (n + 1) p r =
      ∑ q : Row, if validRow p r q then completions n r q else 0 := by
  unfold completions
  rw [splitRows]
  simp only [valid, Fin.cons_zero, Fin.tail_cons, Bool.and_eq_true, ite_and,
    sum_ite_irrel, sum_const_zero]


/-- A nonempty layer is classified by size. An empty layer is
classified by how many vertices still need coverage from below. -/
private inductive State
  | single | double | full | need0 | need1 | need2 | need3

open State

private def state (p r : Row) : State :=
  match r with
  | (true, true, true) => full
  | (true, true, false) | (true, false, true) | (false, true, true) => double
  | (false, false, false) =>
    match p with
    | (true, true, true) => need0
    | (true, true, false) | (true, false, true) | (false, true, true) => need1
    | (false, false, false) => need3
    | _ => need2
  | _ => single

private def terminal : State → ℤ
  | need1 | need2 | need3 => 0
  | _ => 1

private def nonempty (v : State → ℤ) : ℤ := 3 * v single + 3 * v double + v full

private def step (v : State → ℤ) : State → ℤ
  | single => nonempty v + v need2
  | double => nonempty v + v need1
  | full => nonempty v + v need0
  | need0 => nonempty v + v need3
  | need1 => v single + 2 * v double + v full
  | need2 => v double + v full
  | need3 => v full

/-- Check the transition against the original three vertex tests for
arbitrary weights and also check the bottom boundary where no layer remains. -/
private theorem local_count (p r : Row) (w : State → ℤ) :
    (if validRow p r emptyRow then (1 : ℤ) else 0) = terminal (state p r) ∧
    (∑ q : Row, if validRow p r q then w (state r q) else 0) = step w (state p r) := by
  obtain ⟨x, y, z⟩ := r
  cases x <;> cases y <;> cases z <;>
    simp [Fintype.sum_prod_type, validRow, state, terminal, emptyRow, step, nonempty] <;>
    try ring1
  obtain ⟨i, j, k⟩ := p
  cases i <;> cases j <;> cases k <;>
    simp <;> ring

private def v : ℕ → State → ℤ
  | 0 => terminal
  | n + 1 => step (v n)

private theorem count_eq (n : ℕ) (p r : Row) :
    completions n p r = v n (state p r) := by
  induction n generalizing p r with
  | zero => simpa [completions, valid, v] using! (local_count p r terminal).1
  | succ n ih =>
    rw [add_row]
    simp_rw [ih]
    exact (local_count p r (v n)).2

private theorem top (n : ℕ) : a n = v n need0 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [count_top]
    simp [Fintype.sum_prod_type, count_eq, state, emptyRow, v, step, nonempty]
    ring

private theorem annihilate (n : ℕ) (s : State) :
    v (n + 7) s = 7 * v (n + 6) s + 3 * v (n + 5) s + 5 * v (n + 4) s -
      v (n + 3) s - 3 * v (n + 2) s - v (n + 1) s - v n s := by
  induction n generalizing s with
  | zero => cases s <;> norm_num [v, step, nonempty, terminal]
  | succ n ih =>
    change step (v (n + 7)) s =
      7 * step (v (n + 6)) s + 3 * step (v (n + 5)) s + 5 * step (v (n + 4)) s -
        step (v (n + 3)) s - 3 * step (v (n + 2)) s - step (v (n + 1)) s - step (v n) s
    cases s <;> simp only [step, nonempty, ih] <;> ring

theorem initial : a 1 = 7 ∧ a 2 = 51 ∧ a 3 = 383 ∧ a 4 = 2865 ∧
    a 5 = 21449 ∧ a 6 = 160579 ∧ a 7 = 1202181 := by
  norm_num [top, v, step, nonempty, terminal]

/-- The recurrence for all positive starting indices. It also holds
one step earlier if the empty graph is assigned its natural count 1. -/
theorem recurrence (n : ℕ) :
    a (n + 7) = 7 * a (n + 6) + 3 * a (n + 5) + 5 * a (n + 4) -
      a (n + 3) - 3 * a (n + 2) - a (n + 1) - a n := by
  simp only [top]
  exact annihilate n need0

end TriangularPrism
