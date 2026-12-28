import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Hardin's width-three arrays with complementary diagonal neighbours

[OEIS A230063](https://oeis.org/A230063). A row is stored as a centre and
a pair of outer cells. Each outer cell can use only the adjacent centres,
whereas a centre can use either outer cell in either adjacent row.
The proof counts the arrays themselves and then compresses the boundary
information into four continuation counts.
-/

open Finset

namespace DiagonalPairs

abbrev Colour := Fin 3
abbrev Wings := Colour × Colour
abbrev Row := Colour × Wings

/-- Natural-number addition, so 2 + 2 is not reduced modulo 3. -/
def matchCell (x y : Colour) : Bool := x.val + y.val == 2

def hits (c : Colour) (w : Wings) : Bool := matchCell c w.1 || matchCell c w.2

def supplied (p : Option Colour) (x : Colour) : Bool := p.any (matchCell x)

def covers (p : Option Colour) (w : Wings) (q : Option Colour) : Bool :=
  (supplied p w.1 || supplied q w.1) && (supplied p w.2 || supplied q w.2)

def middle (p : Option Row) (c : Colour) : Bool := p.any fun r => hits c r.2

/-- Test all three cells using just the preceding and following rows.
`none` means a missing neighbour at the top or bottom, without wraparound. -/
def validRow (p : Option Row) (r : Row) (q : Option Row) : Bool :=
  covers (p.map Prod.fst) r.2 (q.map Prod.fst) && (middle p r.1 || middle q r.1)

/-- Test the current row and every remaining row, down to the bottom edge. -/
def valid : (n : ℕ) → Option Row → Row → (Fin n → Row) → Bool
  | 0, p, r, _ => validRow p r none
  | n + 1, p, r, xs =>
    validRow p r (some (xs 0)) && valid n (some r) (xs 0) (Fin.tail xs)

/-- Number of valid ternary arrays with three columns. The unused empty
array has count one. The OEIS offset is 1. -/
def a : ℕ → ℤ
  | 0 => 1
  | n + 1 => (Fintype.card {xs : Fin (n + 1) → Row //
      valid n none (xs 0) (Fin.tail xs)} : ℤ)

private def completions (n : ℕ) (p : Option Row) (r : Row) : ℤ :=
  ∑ xs : Fin n → Row, if valid n p r xs then (1 : ℤ) else 0

private theorem splitRows (n : ℕ) (f : (Fin (n + 1) → Row) → ℤ) :
    ∑ xs, f xs = ∑ r : Row, ∑ ys : Fin n → Row, f (Fin.cons r ys) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Row)).sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem count_top (n : ℕ) : a (n + 1) = ∑ r, completions n none r := by
  rw [a, Fintype.card_subtype, ← sum_boole, splitRows]
  simp only [Fin.cons_zero, Fin.tail_cons, completions]

private theorem add_row (n : ℕ) (p : Option Row) (r : Row) :
    completions (n + 1) p r =
      ∑ q : Row, if validRow p r (some q) then completions n (some r) q else 0 := by
  unfold completions
  rw [splitRows]
  simp only [valid, Fin.cons_zero, Fin.tail_cons, Bool.and_eq_true, ite_and,
    sum_ite_irrel, sum_const_zero]

/-- The two outer cells can be satisfied already, can force a single
centre colour below, or can make completion impossible. -/
private def wingsValue (p : Option Colour) (w : Wings) (f : Bool → ℤ) : ℤ :=
  if supplied p w.1 && supplied p w.2 then f true
  else if supplied p w.1 || supplied p w.2 || w.1 == w.2 then f false
  else 0

/-- If the outer cells are satisfied, the new centre has one matching
and two nonmatching choices. A forced centre necessarily matches. -/
private theorem chooseCentre (p : Option Colour) (w : Wings) (g : Bool → ℤ) :
    (∑ c : Colour, if covers p w (some c) then g (hits c w) else 0) =
      wingsValue p w (fun b => if b then g true + 2 * g false else g true) := by
  obtain ⟨l, r⟩ := w
  cases p with
  | none =>
    fin_cases l <;> fin_cases r <;>
      simp +decide [Fin.sum_univ_three, covers, supplied, wingsValue, hits, matchCell, Option.any]
  | some x =>
    fin_cases l <;> fin_cases r <;> fin_cases x <;>
      simp +decide [Fin.sum_univ_three, covers, supplied, wingsValue, hits, matchCell,
        Option.any] <;> ring

/-- Four ordered pairs have exactly one matching cell. Two more force
a future centre by repeating the same nonmatching colour. -/
private theorem chooseWings (c : Colour) (b : Bool) (f : Bool → ℤ) :
    (∑ w : Wings, if b || hits c w then wingsValue (some c) w f else 0) =
      f true + (if b then 6 else 4) * f false := by
  rw [Fintype.sum_prod_type]
  fin_cases c <;> cases b <;>
    simp +decide [Fin.sum_univ_three, supplied, wingsValue, hits, matchCell, Option.any] <;>
    ring

/-- Both arguments say whether a part of the row already has its matches.
The first flag describes the wings and the second describes the centre. -/
private abbrev Counts := Bool → Bool → ℤ

private def step (v : Counts) (a b : Bool) : ℤ :=
  let g := fun t => v true t + (if b then 6 else 4) * v false t
  if a then g true + 2 * g false else g true

private def table : ℕ → Counts
  | 0 => fun a b => if a && b then 1 else 0
  | n + 1 => step (table n)

private theorem count_completions (n : ℕ) (p : Option Row) (r : Row) :
    completions n p r =
      wingsValue (p.map Prod.fst) r.2 (fun a => table n a (middle p r.1)) := by
  induction n generalizing p r with
  | zero =>
    simp [completions, valid, validRow, covers, table, wingsValue, supplied, middle]
    split_ifs <;> simp_all
  | succ n ih =>
    rw [add_row, Fintype.sum_prod_type]
    let g := fun t => table n true t + (if middle p r.1 then 6 else 4) * table n false t
    refine Eq.trans ?_ (chooseCentre (p.map Prod.fst) r.2 g)
    refine sum_congr rfl fun c _ => ?_
    simp only [validRow, Option.map_some, Bool.and_eq_true, ite_and, ih, sum_ite_irrel,
      sum_const_zero]
    split
    · exact chooseWings r.1 (middle p r.1) (fun a => table n a (hits c r.2))
    · rfl

/-- At the top both outer cells must request the same colour.
There are three choices for that colour and three for the centre. -/
private theorem count_eq (n : ℕ) : a (n + 1) = 9 * table n false false := by
  rw [count_top, Fintype.sum_prod_type]
  simp +decide [Fintype.sum_prod_type, count_completions, wingsValue,
    middle, supplied]
  ring

private theorem table_recurrence (n : ℕ) (a b : Bool) :
    table (n + 3) a b =
      7 * table (n + 2) a b + 14 * table (n + 1) a b - 8 * table n a b := by
  induction n generalizing a b with
  | zero => cases a <;> cases b <;> norm_num [table, step]
  | succ n ih =>
    change step (table (n + 3)) a b =
      7 * step (table (n + 2)) a b + 14 * step (table (n + 1)) a b - 8 * step (table n) a b
    cases a <;> cases b <;> simp only [step, ih, ↓reduceIte, Bool.false_eq_true] <;> ring

/-- The three nonempty starting counts, at indices 1 through 3. -/
theorem initial : a 1 = 0 ∧ a 2 = 9 ∧ a 3 = 45 := by
  norm_num [count_eq 0, count_eq 1, count_eq 2, table, step]

/-- Hardin's recurrence, with `n+4` as the first possible output index. -/
theorem recurrence (n : ℕ) :
    a (n + 4) = 7 * a (n + 3) + 14 * a (n + 2) - 8 * a (n + 1) := by
  simp only [count_eq, table_recurrence n]
  ring

/-- [A190981](https://oeis.org/A190981), with its own offset zero. -/
def u : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 9 * u (n + 1) - 4 * u n

private def rhs (n : ℕ) : ℤ := 36 * (-2) ^ n + 9 * (9 * u (n + 1) - 73 * u n)

private theorem rhs_recurrence (n : ℕ) :
    rhs (n + 3) = 7 * rhs (n + 2) + 14 * rhs (n + 1) - 8 * rhs n := by
  simp only [rhs, u, pow_succ]
  ring

/-- R. J. Mathar's identity of 16 December 2026 for the same array count. -/
theorem mathar (n : ℕ) (hn : 1 ≤ n) :
    52 * a n = 36 * (-2) ^ n + 9 * (9 * u (n + 1) - 73 * u n) := by
  change 52 * a n = rhs n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => omega
    | 1 => norm_num [initial.1, rhs, u]
    | 2 => norm_num [initial.2.1, rhs, u]
    | 3 => norm_num [initial.2.2, rhs, u]
    | k + 4 =>
      rw [recurrence, rhs_recurrence (k + 1), ← ih (k + 3) (by omega) (by omega),
        ← ih (k + 2) (by omega) (by omega), ← ih (k + 1) (by omega) (by omega)]
      ring

end DiagonalPairs
