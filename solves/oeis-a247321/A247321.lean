import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The four-level walks of OEIS A247321 and A247352

Clark Kimberling proposed one recurrence for all rows and both column sums.
We count actual paths for any starting level and any accepted set of endpoints.
The recurrence and the four initial terms specify the whole generating function.
-/

open Finset

namespace FourLevels

abbrev Level := Fin 4

/-- The signed vertical difference is measured in ℤ. -/
def allowed (i j : Level) : Bool :=
  decide ((j.val : ℤ) - i.val ∈ ({-1, 1, 2} : Finset ℤ))

/-- Given the starting height, the remaining n heights specify a unique path. -/
def valid (accept : Level → Bool) : (n : ℕ) → Level → (Fin n → Level) → Bool
  | 0, i, _ => accept i
  | n + 1, i, xs => allowed i (xs 0) && valid accept n (xs 0) (Fin.tail xs)

/-- Number of paths whose last height satisfies `accept`. -/
def paths (accept : Level → Bool) (n : ℕ) (i : Level) : ℤ :=
  Fintype.card {xs : Fin n → Level // valid accept n i xs}

/-- First-step decomposition, ordered by starting height. -/
private def step (v : Level → ℤ) : Level → ℤ :=
  ![v 1 + v 2, v 0 + v 2 + v 3, v 1 + v 3, v 2]

private theorem split (n : ℕ) (f : (Fin (n + 1) → Level) → ℤ) :
    ∑ xs, f xs = ∑ j : Level, ∑ ys : Fin n → Level, f (Fin.cons j ys) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Level)).sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem paths_zero (accept : Level → Bool) (i : Level) :
    paths accept 0 i = if accept i then 1 else 0 := by
  rw [paths, Fintype.card_subtype, ← sum_boole]
  by_cases h : accept i = true <;> simp [valid, h]

private theorem paths_succ (accept : Level → Bool) (n : ℕ) :
    paths accept (n + 1) = step (paths accept n) := by
  funext i
  have h : paths accept (n + 1) i =
      ∑ j : Level, if allowed i j then paths accept n j else 0 := by
    simp only [paths, Fintype.card_subtype, ← sum_boole]
    rw [split]
    simp only [valid, Fin.cons_zero, Fin.tail_cons, Bool.and_eq_true, ite_and,
      sum_ite_irrel, sum_const_zero]
  rw [h]
  fin_cases i <;> simp +decide [Fin.sum_univ_four, allowed, step]

private theorem fourth_step (v : Level → ℤ) (i : Level) :
    step (step (step (step v))) i = 3 * step (step v) i + 2 * step v i - v i := by
  fin_cases i <;> simp [step] <;> ring

/-- Kimberling's recurrence, including the first possible index 4. -/
theorem recurrence (accept : Level → Bool) (n : ℕ) (i : Level) :
    paths accept (n + 4) i =
      3 * paths accept (n + 2) i + 2 * paths accept (n + 1) i - paths accept n i := by
  simp only [paths_succ]
  exact fourth_step _ _

/-- Store coefficients in order of increasing degree. -/
def initial (i : Level) (accept : Level → Bool) : ℤ × ℤ × ℤ × ℤ :=
  (paths accept 0 i, paths accept 1 i, paths accept 2 i, paths accept 3 i)

def endsAt (j : Level) (k : Level) : Bool := decide (j = k)

/-- A247321, bottom to top, followed by the column sum. -/
theorem from_zero :
    initial 0 (endsAt 0) = (1, 0, 1, 1) ∧
    initial 0 (endsAt 1) = (0, 1, 1, 2) ∧
    initial 0 (endsAt 2) = (0, 1, 1, 4) ∧
    initial 0 (endsAt 3) = (0, 0, 2, 2) ∧
    initial 0 (fun _ => true) = (1, 2, 5, 9) := by
  simp [initial, paths_succ, step, paths_zero, endsAt]

/-- A247352, bottom to top, followed by the column sum. -/
theorem from_one :
    initial 1 (endsAt 0) = (0, 1, 0, 2) ∧
    initial 1 (endsAt 1) = (1, 0, 2, 2) ∧
    initial 1 (endsAt 2) = (0, 1, 2, 3) ∧
    initial 1 (endsAt 3) = (0, 1, 1, 4) ∧
    initial 1 (fun _ => true) = (1, 3, 5, 11) := by
  simp [initial, paths_succ, step, paths_zero, endsAt]

/-- Coefficients after multiplication by 1 − 3x² − 2x³ + x⁴. -/
def product (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => f 0
  | 1 => f 1
  | 2 => f 2 - 3 * f 0
  | 3 => f 3 - 3 * f 1 - 2 * f 0
  | n + 4 => f (n + 4) - 3 * f (n + 2) - 2 * f (n + 1) + f n

/-- The generating function in coefficient form for every choice of endpoints. -/
theorem generating_function (i : Level) (accept : Level → Bool) (a b c d : ℤ)
    (h : initial i accept = (a, b, c, d)) (n : ℕ) :
    product (fun k => paths accept k i) n =
      ([a, b, c - 3 * a, d - 3 * b - 2 * a][n]?).getD 0 := by
  simp only [initial, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := h
  match n with
  | 0 | 1 | 2 | 3 => rfl
  | n + 4 =>
    change paths accept (n + 4) i - 3 * paths accept (n + 2) i -
      2 * paths accept (n + 1) i + paths accept n i = 0
    rw [recurrence]
    ring

end FourLevels
