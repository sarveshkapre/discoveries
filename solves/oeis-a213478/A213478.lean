import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! # Complete paths on a ladder (A213478 and A214119)

Use coordinates relative to the current tip. The current row is false.
The blocked cells are the board exterior and the closed neighborhoods
of all vertices strictly before the tip. Every legal move is tried.
The terminal weight can pick a particular final column or count all paths.
-/

namespace Ladder

open scoped Classical
open Nat (fib)

abbrev Ban := ℤ → Bool → Prop
abbrev Pay := ℤ → ℕ
abbrev Search := Ban → Pay → ℕ

def board (l r : ℕ) : Ban := fun z _ => z < -(l : ℤ) ∨ (r : ℤ) < z

/-- Recenter after a horizontal move, adding the old tip's closed neighborhood. -/
def slide (b : Ban) (d : ℤ) : Ban := fun z row =>
  b (z + d) row ∨ z + d = 0 ∨ row = false ∧ (z + d = 1 ∨ z + d = -1)

/-- Cross to the other row, interchanging row names. -/
def turn (b : Ban) : Ban := fun z row =>
  b z (!row) ∨ z = 0 ∨ row = true ∧ (z = 1 ∨ z = -1)

def offset (f : Pay) (d : ℤ) : Pay := fun z => f (z + d)

noncomputable def horizontal (c : Search) (b : Ban) (f : Pay) (d : ℤ) : ℕ :=
  if b d false then 0 else c (slide b d) (offset f d)

noncomputable def walk : ℕ → Search
  | 0, _, _ => 0
  | k + 1, b, f =>
    if b 1 false ∧ b (-1) false ∧ b 0 true then f 0
    else horizontal (walk k) b f 1 + horizontal (walk k) b f (-1) +
      if b 0 true then 0 else walk k (turn b) f

/-- Along direction d, columns 1 through r are free. Immediately after a
vertical step, only the opposite row of column 1 is additionally blocked. -/
private def Ahead (b : Ban) (d : ℤ) (r : ℕ) (crossed : Bool) : Prop :=
  ∀ z : ℤ, 1 ≤ z → ∀ y, b (z * d) y ↔
    (r : ℤ) < z ∨ z = 1 ∧ crossed = true ∧ y = true

private def UnitDir (d : ℤ) : Prop := d = 1 ∨ d = -1

private lemma at_one {b : Ban} {d : ℤ} {r : ℕ} {t : Bool} (h : Ahead b d r t) (y : Bool) :
    b d y ↔ r = 0 ∨ t = true ∧ y = true := by
  simpa using h 1 le_rfl y

private lemma turn_ahead {b : Ban} {d : ℤ} {r : ℕ} (hd : UnitDir d)
    (h : Ahead b d r false) : Ahead (turn b) d r true := by
  intro z hz y
  unfold turn
  rw [h z hz]
  rcases hd with rfl | rfl <;> cases y <;> simp <;> omega

private lemma slide_ahead {b : Ban} {d : ℤ} {r : ℕ} {t : Bool} (hd : UnitDir d)
    (h : Ahead b d (r + 1) t) : Ahead (slide b d) d r false := by
  intro z hz y
  unfold slide
  rw [show z * d + d = (z + 1) * d by ring, h (z + 1) (by omega)]
  rcases hd with rfl | rfl <;> cases y <;> simp <;> omega

private lemma slide_cross {b : Ban} {d : ℤ} {r : ℕ} {t : Bool}
    (h : Ahead b d (r + 1) t) : slide b d 0 true ↔ t = true ∨ d = 0 := by
  simp [slide, at_one h]

private lemma one_side {b : Ban} {d : ℤ} (hd : UnitDir d)
    (back : b (-d) false) (k : ℕ) (f : Pay) :
    walk (k + 1) b f =
      if b d false ∧ b 0 true then f 0
      else horizontal (walk k) b f d + if b 0 true then 0 else walk k (turn b) f := by
  rcases hd with rfl | rfl
  · by_cases h : b 0 true <;> by_cases g : b 1 false <;>
      simp [walk, h, g, back, horizontal]
  · rw [neg_neg] at back
    by_cases h : b 0 true <;> by_cases g : b (-1) false <;>
      simp [walk, h, g, back, horizontal]

private def rate (r : ℕ) (lock : Bool) := if lock then fib (r + 1) else fib (r + 2)

private lemma moved {r : ℕ} {d : ℤ} (hd : UnitDir d)
    (ih : ∀ {b : Ban} {v : Bool}, (∀ y, b (-d) y) → Ahead b d r false →
      (b 0 true ↔ v = true) → ∀ j, 2 * r + 2 ≤ j → ∀ f,
        walk j b f = rate r v * f (r * d))
    {c : Ban} {t : Bool} (h : Ahead c d (r + 1) t) (j : ℕ) (hj : 2 * r + 2 ≤ j) (f : Pay) :
    horizontal (walk j) c f d = rate r t * f ((↑r + 1) * d) := by
  have hv : slide c d 0 true ↔ t = true := by
    rw [slide_cross h, or_iff_left (show d ≠ 0 by rcases hd with rfl | rfl <;> decide)]
  have rear (y : Bool) : slide c d (-d) y := Or.inr (.inl (neg_add_cancel d))
  unfold horizontal
  rw [if_neg (by simp [at_one h]), ih rear (slide_ahead hd h) hv j hj]
  simp [offset, add_mul]

/-- After committing to one direction, there is a Fibonacci number of
completions, all with the same final column. -/
private lemma straight (r : ℕ) {d : ℤ} (hd : UnitDir d)
    {b : Ban} {v : Bool} (back : ∀ y, b (-d) y) (front : Ahead b d r false)
    (lock : b 0 true ↔ v = true) (k : ℕ) (hk : 2 * r + 2 ≤ k) (f : Pay) :
    walk k b f = rate r v * f (r * d) := by
  induction r generalizing b v k f with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 + 1 := ⟨k - 2, by omega⟩
    have rear : turn b (-d) false := Or.inl (back true)
    have endHere : b d false := (at_one front _).mpr (.inl rfl)
    have endAcross : turn b d false := Or.inl ((at_one front _).mpr (.inl rfl))
    have block : turn b 0 true := Or.inr (.inl rfl)
    rw [one_side hd (back _)]
    cases v <;> simp [lock, endHere, rate, horizontal, one_side hd rear, endAcross, block]
  | succ r ih =>
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 + 1 := ⟨k - 2, by omega⟩
    have rear : turn b (-d) false := Or.inl (back true)
    have block : turn b 0 true := Or.inr (.inl rfl)
    have ht := turn_ahead hd front
    have across : walk (k + 1) (turn b) f = rate r true * f ((↑r + 1) * d) := by
      rw [one_side hd rear, if_neg (by simp [at_one ht]), moved hd ih ht k (by omega)]
      simp [block]
    rw [one_side hd (back _), if_neg (by simp [at_one front]), moved hd ih front (k + 1) (by omega)]
    cases v
    · simp only [lock, Bool.false_eq_true, if_false, if_true, across, rate,
        Nat.cast_succ]
      rw [Nat.fib_add_two (n := r + 1)]
      ring
    · simp [lock, rate]

def ways (r : ℕ) := if r = 0 then 0 else fib (r + 2)

private lemma depart (d : ℤ) (hd : UnitDir d) (b : Ban) (r : ℕ)
    (h : Ahead b d r false) (k : ℕ) (hk : 2 * r ≤ k) (f : Pay) :
    horizontal (walk (k + 1)) b f d + horizontal (walk k) (turn b) f d =
      ways r * f (r * d) := by
  cases r with
  | zero =>
    have h' : b d false := (at_one h _).mpr (.inl rfl)
    have h'' : turn b d false := (at_one (turn_ahead hd h) _).mpr (.inl rfl)
    simp [horizontal, h', h'', ways]
  | succ r =>
    rw [moved hd (straight r hd) h (k + 1) (by omega),
      moved hd (straight r hd) (turn_ahead hd h) k (by omega)]
    simp only [rate, Bool.false_eq_true, if_false, if_true, ways, Nat.succ_ne_zero, Nat.cast_succ]
    rw [Nat.fib_add_two (n := r + 1)]
    ring

/-- All complete paths, weighted by the displacement of the final column.
The formula is independent of any sufficiently large search bound. -/
theorem distribution (l r : ℕ) (size : 0 < l + r) (k : ℕ)
    (hk : 2 * (l + r) + 2 ≤ k) (f : Pay) :
    walk k (board l r) f = ways l * f (-(l : ℤ)) + ways r * f r := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 + 1 := ⟨k - 2, by omega⟩
  have right : Ahead (board l r) 1 r false := by
    intro z hz y
    simp [board]
    omega
  have left : Ahead (board l r) (-1) l false := by
    intro z hz y
    simp [board]
    omega
  have L := depart (-1) (.inr rfl) _ _ left k (by omega) f
  have R := depart 1 (.inl rfl) _ _ right k (by omega) f
  have free : ¬board l r 0 true := by unfold board; omega
  have blocked : turn (board l r) 0 true := Or.inr (.inl rfl)
  have openSide : ¬(turn (board l r) 1 false ∧ turn (board l r) (-1) false ∧
      turn (board l r) 0 true) := by
    simp [turn, board]
    omega
  rw [walk, if_neg (fun h => free h.2.2), if_neg free, walk, if_neg openSide,
    if_pos blocked]
  simp only [mul_neg, mul_one] at L R
  omega


/-- One-based column k on a board with n columns. -/
noncomputable def starting (n k : ℕ) :=
  walk (2 * n) (board (k - 1) (n - k)) (fun _ => 1)

/-- For a prescribed final row, each relative path lifts to exactly one
initial row. Sum over zero-based initial columns i. -/
noncomputable def ending (n k : ℕ) :=
  ∑ i ∈ Finset.range n, walk (2 * n) (board i (n - 1 - i))
    (fun z => if z + (i : ℤ) + 1 = k then 1 else 0)

theorem starts (n k : ℕ) (hn : 2 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    starting n k = ways (k - 1) + ways (n - k) := by
  unfold starting
  rw [distribution _ _ (by omega) _ (by omega)]
  simp

theorem first (n : ℕ) (hn : 2 ≤ n) : starting n 1 = fib (n + 1) := by
  rw [starts n 1 hn le_rfl (by omega)]
  simp [ways, show n - 1 ≠ 0 by omega, show n - 1 + 2 = n + 1 by omega]

theorem inside (n k : ℕ) (hk : 1 < k) (hkn : k < n) :
    starting n k = fib (n - k + 2) + fib (k + 1) := by
  rw [starts n k (by omega) (by omega) (by omega), add_comm]
  simp [ways, show n - k ≠ 0 by omega, show k - 1 ≠ 0 by omega,
    show k - 1 + 2 = k + 1 by omega]

private lemma mass (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ Finset.range n, ways i) + 3 = fib (n + 3) := by
  induction n, hn using Nat.le_induction with
  | base => simp [ways]; decide
  | succ n hn ih =>
    rw [Finset.sum_range_succ, show ways n = fib (n + 2) by simp [ways, show n ≠ 0 by omega],
      show n + 1 + 3 = n + 2 + 2 by omega, Nat.fib_add_two (n := n + 2),
      show n + 2 + 1 = n + 3 by omega]
    omega

theorem ends (n : ℕ) (hn : 2 ≤ n) : ending n 1 = fib (n + 3) - 3 := by
  have h := mass n (by omega)
  rw [← h, Nat.add_sub_cancel]
  apply Finset.sum_congr rfl
  intro i hi
  have := Finset.mem_range.mp hi
  rw [distribution _ _ (by omega) _ (by omega), if_pos (by omega), if_neg (by omega)]
  simp

theorem no_interior_end (n k : ℕ) (hk : 1 < k) (hkn : k < n) : ending n k = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have := Finset.mem_range.mp hi
  rw [distribution _ _ (by omega) _ (by omega), if_neg (by omega), if_neg (by omega)]
  simp

theorem index_check : starting 2 1 = 2 ∧ fib (2 - 1 + 2) + fib (1 + 1) = 3 := by
  rw [first 2 le_rfl]
  decide


end Ladder
