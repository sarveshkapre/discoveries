import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases

/-!
# Two independent words for the pressure-two ladder (A217022)

Every move changes checkerboard colour. Within a colour class, only the
three-letter factor right, vertical, left can violate the arrival limit.
We prove the bijection, count the words and derive the recurrence for
the squares. The finite-function sum uses the same head/tail device as
the earlier four-letter count in A250387. The power series calculation
adapts the coefficient extraction in A019479.
-/

noncomputable section

namespace Ladder

open Finset
open scoped Classical

variable {n : ℕ}

abbrev Cell (n : ℕ) := Fin n × Bool
abbrev Code (n : ℕ) := Fin n → Fin 3

def neighbor (x y : Cell n) : Prop :=
  (x.1 = y.1 ∧ x.2 ≠ y.2) ∨
  ((x.1.val + 1 = y.1.val ∨ y.1.val + 1 = x.1.val) ∧ x.2 = y.2)

/-- No three distinct elements arrive at the same site. -/
def pressure (m : Cell n → Cell n) : Prop :=
  ∀ x y z, m x = m y → m y = m z → x = y ∨ y = z ∨ x = z

def movements (n : ℕ) :=
  {m : Cell n → Cell n // (∀ x, neighbor x (m x)) ∧ pressure m}

def total (n : ℕ) : ℤ := Nat.card (movements n)

/-- A code letter 0, 1, 2 moves left, vertically, right, respectively.
The target column plus one is the index plus the letter. -/
def land (w : Code n) (i : Fin n) : ℕ := i.val + (w i).val

def fits (w : Code n) : Prop := ∀ i, 1 ≤ land w i ∧ land w i ≤ n

def clear (w : Code n) : Prop :=
  ∀ i j k, i < j → j < k → land w i = land w j → land w j ≠ land w k

abbrev Word (n : ℕ) := {w : Code n // fits w ∧ clear w}

def side (n : ℕ) : ℤ := Nat.card (Word n)

private def shade (i : ℕ) : Bool := decide (i % 2 = 1)

private lemma flip (i : ℕ) : shade (i + 1) = !shade i := by
  apply Bool.eq_iff_iff.mpr
  simp [shade]
  omega

private def cell (b : Bool) (i : Fin n) : Cell n := (i, b ^^ shade i.val)

private def color (x : Cell n) := x.2 ^^ shade x.1.val

private lemma cell_color (x : Cell n) : cell (color x) x.1 = x := by
  simp [cell, color]

private lemma color_cell (b : Bool) (i : Fin n) : color (cell b i) = b := by
  simp [cell, color]

private lemma edge (b c : Bool) (i j : Fin n) :
    neighbor (cell b i) (cell c j) ↔
      c = !b ∧ i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 := by
  simp only [neighbor, cell]
  rcases lt_trichotomy i.val j.val with h | h | h
  · by_cases e : i.val + 1 = j.val
    · rw [← e, flip]
      have ne : i ≠ j := by omega
      simp [ne, show i.val ≤ i.val + 1 + 1 by omega]
      cases b <;> cases c <;> cases shade i.val <;> simp
    · have : ¬ j.val ≤ i.val + 1 := by omega
      simp [this, e, show j.val + 1 ≠ i.val by omega, show i ≠ j by omega]
  · obtain rfl := Fin.ext h
    cases b <;> cases c <;> cases shade i.val <;> simp
  · by_cases e : j.val + 1 = i.val
    · rw [← e, flip]
      have ne : i ≠ j := by omega
      simp [ne, show j.val ≤ j.val + 1 + 1 by omega]
      cases b <;> cases c <;> cases shade j.val <;> simp
    · have : ¬ i.val ≤ j.val + 1 := by omega
      simp [this, e, show i.val + 1 ≠ j.val by omega, show i ≠ j by omega]

private def target (w : Word n) (i : Fin n) : Fin n :=
  ⟨land w.val i - 1, by have := w.property.1 i; omega⟩

private lemma target_eq (w : Word n) (i : Fin n) :
    (target w i).val + 1 = land w.val i :=
  Nat.sub_add_cancel (w.property.1 i).1

private def move (W : Bool → Word n) (x : Cell n) : Cell n :=
  cell (!color x) (target (W (color x)) x.1)

private lemma on_cell (W : Bool → Word n) (b : Bool) (i : Fin n) :
    move W (cell b i) = cell (!b) (target (W b) i) := by
  simp [move, color_cell, show (cell b i).1 = i from rfl]

private lemma at_most_two (w : Word n) (i j k : Fin n)
    (h : target w i = target w j) (e : target w j = target w k) :
    i = j ∨ j = k ∨ i = k := by
  have bad (u v r : Fin n) (hu : u < v) (hv : v < r)
      (huv : target w u = target w v) (hvr : target w v = target w r) : False := by
    apply w.property.2 u v r hu hv
    · rw [← target_eq, ← target_eq, huv]
    · rw [← target_eq, ← target_eq, hvr]
  have impossible (u v r : Fin n) (hu : target w u = target w j)
      (hv : target w v = target w j) (hr : target w r = target w j) :
      ¬ (u < v ∧ v < r) :=
    fun h' => bad u v r h'.1 h'.2 (hu.trans hv.symm) (hv.trans hr.symm)
  have a := impossible i j k h rfl e.symm
  have b := impossible i k j h e.symm rfl
  have c := impossible j i k rfl h e.symm
  have d := impossible j k i rfl e.symm h
  have f := impossible k i j e.symm h rfl
  have g := impossible k j i e.symm rfl h
  omega

private lemma legal (W : Bool → Word n) :
    (∀ x, neighbor x (move W x)) ∧ pressure (move W) := by
  constructor
  · intro x
    conv_lhs => rw [← cell_color x]
    rw [move, edge]
    have := target_eq (W (color x)) x.1
    unfold land at this
    exact ⟨rfl, by omega, by omega⟩
  · intro x y z h e
    have hx : color x = color y := by simpa [move, color_cell] using congrArg color h
    have hz : color y = color z := by simpa [move, color_cell] using congrArg color e
    rw [move, move, hx] at h
    rw [move, move, ← hz] at e
    have t := at_most_two (W (color y)) x.1 y.1 z.1 (congrArg Prod.fst h) (congrArg Prod.fst e)
    rcases t with q | q | q
    · exact Or.inl (by rw [← cell_color x, hx, q, cell_color])
    · exact Or.inr (Or.inl (by rw [← cell_color y, hz, q, cell_color]))
    · exact Or.inr (Or.inr (by rw [← cell_color x, hx, hz, q, cell_color]))

private def build (W : Bool → Word n) : movements n := ⟨move W, legal W⟩

private lemma build_inj : Function.Injective (build (n := n)) := by
  intro u v he
  funext b
  apply Subtype.ext
  funext i
  have h : move u (cell b i) = move v (cell b i) := congrFun (congrArg Subtype.val he) _
  rw [on_cell, on_cell] at h
  have e : target (u b) i = target (v b) i := congrArg Prod.fst h
  have f := target_eq (u b) i
  rw [e, target_eq] at f
  unfold land at f
  omega

private lemma build_surj : Function.Surjective (build (n := n)) := by
  rintro ⟨m, hm, hp⟩
  let j (b : Bool) (i : Fin n) := (m (cell b i)).1
  have e (b : Bool) (i : Fin n) :
      m (cell b i) = cell (!b) (j b i) ∧ i.val ≤ (j b i).val + 1 ∧
        (j b i).val ≤ i.val + 1 := by
    have h := hm (cell b i)
    conv_rhs at h => rw [← cell_color (m _)]
    rw [edge] at h
    exact ⟨by unfold j; rw [← h.1, cell_color], h.2⟩
  let w (b : Bool) : Code n := fun i =>
    ⟨(j b i).val + 1 - i.val, by have := (e b i).2; omega⟩
  have eq (b : Bool) (i : Fin n) : land (w b) i = (j b i).val + 1 := by
    exact Nat.add_sub_of_le (e b i).2.1
  have he (b : Bool) (i k : Fin n) (h : land (w b) i = land (w b) k) :
      m (cell b i) = m (cell b k) := by
    rw [eq, eq] at h
    rw [(e b i).1, (e b k).1, Fin.ext (Nat.add_right_cancel h)]
  have valid (b : Bool) : fits (w b) ∧ clear (w b) := by
    constructor
    · intro i
      rw [eq]
      omega
    · intro i k r hik hkr h g
      have q := hp _ _ _ (he b i k h) (he b k r g)
      simp only [cell, Prod.mk.injEq] at q
      omega
  let W : Bool → Word n := fun b => ⟨w b, valid b⟩
  refine ⟨W, Subtype.ext (funext fun x => ?_)⟩
  have q (b : Bool) (i : Fin n) : target (W b) i = j b i := by
    apply Fin.ext
    exact Nat.add_right_cancel ((target_eq (W b) i).trans (eq b i))
  change move W x = m x
  rw [← cell_color x, on_cell, q, (e ..).1]

theorem square (n : ℕ) : total n = side n ^ 2 := by
  have hc : Nat.card Bool = 2 := by simp [Nat.card_eq_fintype_card]
  unfold total side
  let bij := Equiv.ofBijective (build (n := n)) ⟨build_inj, build_surj⟩
  rw [← Nat.card_congr bij, Nat.card_fun, hc, Nat.cast_pow]

/-! ## Boundary conditions for a suffix -/

private def right (w : Code n) := ∀ i, land w i ≤ n
private def noLeft (w : Code n) := ∀ i, land w i ≠ 0
private def noPair (w : Code n) :=
  ∀ i j, i < j → land w i = 1 → land w j ≠ 1

private def push (d : Fin 3) (w : Code n) : Code (n + 1) := Fin.cons d w

@[simp] private theorem push_first (d : Fin 3) (w : Code n) :
    land (push d w) 0 = d.val := by simp [land, push]

@[simp] private theorem push_tail (d : Fin 3) (w : Code n) (i : Fin n) :
    land (push d w) i.succ = land w i + 1 := by simp [land, push, Nat.add_right_comm]

private lemma right_push (d : Fin 3) (w : Code n) :
    right (push d w) ↔ d.val ≤ n + 1 ∧ right w := by
  simp [right, Fin.forall_fin_succ]

private lemma left_push (d : Fin 3) (w : Code n) :
    noLeft (push d w) ↔ d ≠ 0 := by
  simp [noLeft, Fin.forall_fin_succ]

private lemma pair_push (d : Fin 3) (w : Code n) :
    noPair (push d w) ↔ (d = 1 → noLeft w) := by
  simp [noPair, Fin.forall_fin_succ, noLeft]
  constructor
  · intro h hd i
    subst d
    exact h.1 i rfl
  · intro h
    constructor
    · exact fun i he => h (Fin.ext he) i
    · intro i j hij _ e
      unfold land at e
      omega

private lemma clear_push (d : Fin 3) (w : Code n) :
    clear (push d w) ↔ (d = 2 → noPair w) ∧ clear w := by
  simp [clear, Fin.forall_fin_succ]
  intro _
  constructor
  · intro h hd i j hij hi hj
    subst d
    exact h i j hij (by simp [hi]) (hi.trans hj.symm)
  · intro h i j hij hi e
    have p : 0 < land w j := by unfold land; omega
    exact h (by omega) i j hij (by omega) (by omega)

private def allOK (w : Code n) : Prop := right w ∧ clear w
private def firstOK (w : Code n) : Prop := noLeft w ∧ allOK w
private def pairOK (w : Code n) : Prop := noPair w ∧ allOK w

private def flag (p : Prop) : ℤ := if p then 1 else 0

@[simp] private lemma flag_false : flag False = 0 := by simp [flag]

private def number (p : Code n → Prop) : ℤ :=
  ∑ w : Code n, flag (p w)

private lemma by_head (p : Code (n + 1) → Prop) :
    number p = number (fun w : Code n => p (push 0 w)) +
      number (fun w : Code n => p (push 1 w)) +
      number (fun w : Code n => p (push 2 w)) := by
  unfold number
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 3))
    (fun w => flag (p w)), Fintype.sum_prod_type, Fin.sum_univ_three]
  rfl

private def free (n : ℕ) := number (allOK (n := n))
private def paired (n : ℕ) := number (pairOK (n := n))

private lemma count_side (n : ℕ) : side n = number (firstOK (n := n)) := by
  unfold side Word
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← sum_boole]
  unfold number
  refine sum_congr rfl fun w _ => ?_
  have he : fits w ↔ noLeft w ∧ right w := by
    unfold fits noLeft right
    exact ⟨fun h => ⟨fun i => by have := h i; omega, fun i => (h i).2⟩,
      fun h i => ⟨by have := h.1 i; omega, h.2 i⟩⟩
  have e : fits w ∧ clear w ↔ firstOK w := by simp [he, firstOK, allOK, and_assoc]
  by_cases h : firstOK w
  · simp [flag, h, e.mpr h]
  · simp [flag, h, mt e.mp h]

private lemma free_next (n : ℕ) : free (n + 1) = free n + side (n + 1) := by
  unfold free
  rw [count_side, by_head, by_head firstOK]
  simp [firstOK, allOK, left_push, right_push, clear_push, add_assoc, number]

private lemma pair_next (n : ℕ) : paired (n + 1) = side (n + 1) + side n := by
  unfold paired
  rw [count_side, count_side, by_head, by_head firstOK]
  simp [firstOK, pairOK, allOK, left_push, right_push, clear_push, pair_push, number]
  ring

private lemma side_next (n : ℕ) : side (n + 2) = free (n + 1) + paired (n + 1) := by
  unfold free paired
  rw [count_side, by_head]
  simp [firstOK, pairOK, allOK, left_push, right_push, clear_push, number,
    and_left_comm]

theorem side_step (n : ℕ) : side (n + 3) = 3 * side (n + 2) - side n := by
  linarith [side_next n, side_next (n + 1), pair_next n, pair_next (n + 1),
    free_next (n + 1)]

theorem initial : side 0 = 1 ∧ side 1 = 1 ∧ side 2 = 4 := by
  have e : side 0 = 1 := by
    rw [count_side]
    simp [number, flag, firstOK, allOK, right, clear, noLeft]
  have f : free 0 = 1 := by simp [free, number, flag, allOK, right, clear]
  have g : side 1 = 1 := by
    rw [count_side, by_head]
    simp [firstOK, allOK, number, noLeft, flag, right, clear]
  exact ⟨e, g, by linarith [side_next 0, free_next 0, pair_next 0]⟩

/-- The sixth-order relation for the number of movements. Index zero
is the empty board. -/
theorem recurrence (n : ℕ) :
    total (n + 6) = 9 * total (n + 5) - 3 * total (n + 4) - 25 * total (n + 3) +
      9 * total (n + 2) + 3 * total (n + 1) - total n := by
  simp only [square]
  rw [side_step (n + 3), side_step (n + 2), side_step (n + 1), side_step n]
  ring

open PowerSeries

private lemma through_five :
    total 0 = 1 ∧ total 1 = 1 ∧ total 2 = 16 ∧ total 3 = 121 ∧
    total 4 = 1024 ∧ total 5 = 8464 := by
  simp only [square]
  rw [side_step 2, side_step 1, side_step 0, initial.1, initial.2.1, initial.2.2]
  norm_num

/-- Barker's generating function, after clearing the denominator.
The subtracted unit removes the empty board from the table. -/
theorem series :
    (PowerSeries.mk total - 1) *
      ((1 - C 9 * X + C 6 * X ^ 2 - X ^ 3) * (1 - C 3 * X ^ 2 - X ^ 3)) =
      X * (1 + C 7 * X - C 20 * X ^ 2 + C 8 * X ^ 3 + C 2 * X ^ 4 - X ^ 5) := by
  suffices PowerSeries.mk total *
      (1 - C 9 * X ^ 1 + C 3 * X ^ 2 + C 25 * X ^ 3 - C 9 * X ^ 4 - C 3 * X ^ 5 + X ^ 6) =
      C 1 - C 8 * X ^ 1 + C 10 * X ^ 2 + C 5 * X ^ 3 - X ^ 4 - X ^ 5 by
    norm_num at this ⊢
    linear_combination this
  ext n
  have shift (c : ℤ) (k : ℕ) :
      PowerSeries.mk total * (C c * X ^ k) =
      C c * (PowerSeries.mk total * X ^ k) := mul_left_comm ..
  simp only [mul_add, mul_sub, mul_one, shift, map_add, map_sub, coeff_C_mul,
    coeff_mul_X_pow', coeff_C, coeff_X_pow, coeff_mk]
  by_cases h : n < 6
  · obtain ⟨a, b, c, d, e, f⟩ := through_five
    interval_cases n <;> norm_num [a, b, c, d, e, f]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ n by omega)
    rw [Nat.add_comm]
    simp (disch := omega) only [if_neg, if_pos, show m + 6 - 1 = m + 5 by omega,
      show m + 6 - 2 = m + 4 by omega, show m + 6 - 3 = m + 3 by omega,
      show m + 6 - 4 = m + 2 by omega, show m + 6 - 5 = m + 1 by omega,
      Nat.add_sub_cancel]
    have := recurrence m
    omega

end Ladder
