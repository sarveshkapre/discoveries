import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rectangles with different numbers of clockwise rises (OEIS A205193)

Hardin's two all-width recurrences have a common transfer calculation.
This file checks that calculation for arbitrary initial and terminal data
and proves the original array count from first principles for A205187.
The geometric correspondence for general rectangles is in the README.
-/

open Finset

namespace RiseRectangles

/-- At state t an empty site decreases the state by one, stopping at zero.
There are c(t) ways to occupy the site and return to state w. -/
def run (w : ℕ) (c R : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, t => R t
  | m + 1, t => run w c R m (t - 1) + c t * run w c R m w

variable (w : ℕ) (c R : ℕ → ℤ)

/-- Follow the countdown until the first occupied site, or all the way to zero. -/
private theorem unwind (m t : ℕ) :
    run w c R (m + t) t = run w c R m 0 +
      ∑ j ∈ range t, c (j + 1) * run w c R (m + j) w := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [← Nat.add_assoc, run, Nat.add_sub_cancel, ih, sum_range_succ, add_assoc]

/-- Residual of the recurrence, with m the smallest index involved. -/
private def residual (f : ℕ → ℤ) (m : ℕ) : ℤ :=
  f (m + w + 1) - f (m + w) - c 0 * f m -
    ∑ j ∈ range w, c (j + 1) * (f (m + j + 1) - f (m + j))

private theorem top (m : ℕ) :
    residual w c (fun n => run w c R n w) m = 0 := by
  dsimp only [residual]
  rw [show m + w + 1 = m + 1 + w by omega, unwind, unwind, run]
  simp only [Nat.zero_sub, mul_sub, sum_sub_distrib, Nat.add_right_comm m 1]
  ring

private theorem descend (m t : ℕ) :
    residual w c (fun n => run w c R n (t + 1)) (m + 1) =
      residual w c (fun n => run w c R n t) m +
        c (t + 1) * residual w c (fun n => run w c R n w) m := by
  dsimp only [residual]
  have step (j : ℕ) :
      run w c R (m + 1 + j) (t + 1) =
        run w c R (m + j) t + c (t + 1) * run w c R (m + j) w := by
    rw [Nat.add_right_comm, run, Nat.add_sub_cancel]
  have first : run w c R (m + 1) (t + 1) =
      run w c R m t + c (t + 1) * run w c R m w := step 0
  simp only [Nat.add_assoc (m + 1), step, first, ← Nat.add_assoc m]
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, mul_sum,
    mul_left_comm (c (t + 1))]
  ring

private theorem at_state (t : ℕ) (ht : t ≤ w) (m : ℕ) :
    residual w c (fun n => run w c R n t) m = 0 := by
  induction ht using Nat.decreasingInduction generalizing m with
  | self => exact top w c R m
  | of_succ t _ ih =>
    simpa only [descend, top, mul_zero, add_zero] using ih (m + 1)

/-- Arbitrary signed weights allow both compressed boundaries. -/
def transfer (L : ℕ → ℤ) (m : ℕ) : ℤ :=
  ∑ t ∈ range (w + 1), L t * run w c R m t

private theorem universal (L : ℕ → ℤ) (m : ℕ) :
    residual w c (transfer w c R L) m = 0 := by
  have h := sum_eq_zero (s := range (w + 1))
    (f := fun t => L t * residual w c (fun n => run w c R n t) m)
    (fun t ht => by rw [at_state w c R t (Nat.le_of_lt_succ (mem_range.mp ht)), mul_zero])
  unfold residual at h ⊢
  unfold transfer
  simp only [mul_sub, mul_sum, sum_sub_distrib] at *
  rw [sum_comm (s := range w), sum_comm (s := range w)]
  simpa only [mul_left_comm] using h

def oddChoices (t : ℕ) : ℤ := if t = 0 then 2 else 1

def evenChoices (t : ℕ) : ℤ := if t % 2 = 0 then 1 else 0

/-- Width parameter k = 2w+1. One site represents two rows. -/
theorem odd_width (L : ℕ → ℤ) (m : ℕ) :
    let f := transfer w oddChoices R L
    f (m + w + 1) = 2 * f (m + w) + f m := by
  have h := universal w oddChoices R L m
  simp only [residual, oddChoices, Nat.succ_ne_zero, ↓reduceIte, one_mul] at h
  simp only [Nat.add_assoc m] at h
  rw [sum_range_sub (fun j => transfer w oddChoices R L (m + j)) w, Nat.add_zero] at h
  simp only [← Nat.add_assoc, Nat.add_zero] at h
  dsimp
  omega

private theorem pair_terms (h m : ℕ) (f : ℕ → ℤ) :
    ∑ j ∈ range (2 * h + 1), evenChoices (j + 1) * (f (m + j + 1) - f (m + j)) =
      ∑ i ∈ range h, (f (m + 2 * i + 2) - f (m + 2 * i + 1)) := by
  induction h with
  | zero => simp [evenChoices]
  | succ h ih =>
    rw [show 2 * (h + 1) + 1 = 2 * h + 1 + 1 + 1 by omega,
      sum_range_succ, sum_range_succ, ih, sum_range_succ _ h]
    simp [evenChoices, show (2 * h + 1 + 1 + 1) % 2 = 1 by omega,
      show (2 * h + 1 + 1) % 2 = 0 by omega, Nat.add_assoc]

/-- Width parameter k = 2h+2. Group the alternating coefficients in pairs. -/
theorem even_width (h : ℕ) (L : ℕ → ℤ) (m : ℕ) :
    let f := transfer (2 * h + 1) evenChoices R L
    f (m + 2 * h + 2) = f (m + 2 * h + 1) + f m +
      ∑ i ∈ range h, (f (m + 2 * i + 2) - f (m + 2 * i + 1)) := by
  have eq := universal (2 * h + 1) evenChoices R L m
  rw [residual, pair_terms, show evenChoices 0 = 1 by rfl, one_mul] at eq
  dsimp
  rw [sub_eq_zero, sub_eq_iff_eq_add, sub_eq_iff_eq_add] at eq
  rw [← Nat.add_assoc m (2 * h) 1, show m + 2 * h + 1 + 1 = m + 2 * h + 2 by omega] at eq
  exact eq.trans (by rw [add_comm, add_comm _ (transfer _ _ _ _ m), ← add_assoc])

/-! ### Why the two active boundary colours can be compressed -/

/-- A closure test for two active colours. Opposite colours must be farther
apart than w. The two possible failures are disjoint under the sum bound. -/
theorem seam (a b x y : ℕ) (h : a + b + x + y ≤ 2 * w + 1) :
    (if a + x ≤ w ∧ b + y ≤ w then (1 : ℤ) else 0) =
      (if a + x ≤ w then 1 else 0) + (if b + y ≤ w then 1 else 0) - 1 := by
  split_ifs <;> omega

/-- If both colours are still active, neither can occupy a new site. -/
def choices (a b : ℕ) : ℤ :=
  if a = 0 then c b else if b = 0 then c a else 0

/-- Keep both ages explicitly until either a nonempty site resets the
memory to a single colour or the two ends meet. -/
def pairRun (J : ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0, a, b => J a b
  | m + 1, a, b =>
    pairRun J m (a - 1) (b - 1) + choices c a b * run w c R m w

/-- The signed identity at a double state propagates across the middle.
For even widths the active colours have ages of opposite parity.
An empty step reduces a possible boundary sum w+1 to at most w. -/
theorem compress (odd : Bool) (J : ℕ → ℕ → ℤ)
    (hc : c = if odd then oddChoices else evenChoices)
    (hJ : ∀ a b, a ≤ w → b ≤ w → a + b ≤ w →
      J a b = R a + R b - R 0)
    (m a b : ℕ) (ha : a ≤ w) (hb : b ≤ w) (hs : a + b ≤ w + 1)
    (hd : odd = true ∨ a = 0 ∨ b = 0 ∨ a % 2 ≠ b % 2)
    (hend : m = 0 → J a b = R a + R b - R 0) :
    pairRun w c R J m a b = run w c R m a + run w c R m b - run w c R m 0 := by
  induction m generalizing a b with
  | zero => exact hend rfl
  | succ m ih =>
    have jump : choices c a b = c a + c b - c 0 := by
      rw [hc]
      cases odd <;> simp only [choices, Bool.false_eq_true, ↓reduceIte, oddChoices,
        evenChoices] <;> split_ifs <;> simp_all
    have low : a - 1 + (b - 1) ≤ w := by omega
    have parity : odd = true ∨ a - 1 = 0 ∨ b - 1 = 0 ∨
        (a - 1) % 2 ≠ (b - 1) % 2 := by
      rcases hd with h | h | h | h
      · exact .inl h
      · simp [h]
      · simp [h]
      cases a with
      | zero => simp
      | succ a =>
        cases b with
        | zero => simp
        | succ b =>
          refine .inr (.inr (.inr fun he => h ?_))
          simp only [Nat.succ_sub_one] at he
          rw [Nat.add_mod a 1 2, Nat.add_mod b 1 2, he]
    rw [pairRun, ih _ _ (by omega) (by omega) (by omega) parity
      (fun _ => hJ _ _ (by omega) (by omega) low), jump]
    simp only [run, Nat.zero_sub]
    ring

/-- In shifted diagonal coordinates p = i + j and r = i - j + k - 1,
these are exactly the pairs that occur at faces of the rectangle. -/
theorem diamond (n k p r : ℤ) :
    (∃ i j : ℤ, 0 ≤ i ∧ i < n ∧ 0 ≤ j ∧ j < k ∧ p = i + j ∧ r = i - j + k - 1) ↔
    (p + r - (k - 1)) % 2 = 0 ∧ 1 - k ≤ p - r ∧ p - r ≤ k - 1 ∧
      k - 1 ≤ p + r ∧ p + r ≤ 2 * (n - 1) + k - 1 := by
  constructor
  · rintro ⟨i, j, hi, hi', hj, hj', rfl, rfl⟩
    omega
  · intro h
    refine ⟨(p + r - (k - 1)) / 2, p - (p + r - (k - 1)) / 2, ?_⟩
    omega

/-! ### The original two-column array count, A205187 -/

namespace TwoColumns

abbrev Row := Bool × Bool

private def rise (a b : Bool) : ℕ := if !a && b then 1 else 0

def clockwise (r s : Row) : ℕ :=
  rise r.1 r.2 + rise r.2 s.2 + rise s.2 s.1 + rise s.1 r.1

/-- On a binary face, an exceptional count is equivalent to equality on both diagonals. -/
theorem diagonals (r s : Row) :
    clockwise r s ≠ 1 ↔ r.1 = s.2 ∧ r.2 = s.1 := by
  revert r s
  decide

/-- Neighbouring counts differ exactly when one face is ordinary.
Both edge orientations are included. -/
theorem neighbours (a b c d e f : Bool) :
    (clockwise (a,b) (c,d) ≠ clockwise (c,d) (e,f) ↔
      (clockwise (a,b) (c,d) = 1 ↔ clockwise (c,d) (e,f) ≠ 1)) ∧
    (clockwise (a,b) (c,d) ≠ clockwise (b,e) (d,f) ↔
      (clockwise (a,b) (c,d) = 1 ↔ clockwise (b,e) (d,f) ≠ 1)) := by
  revert a b c d e f
  decide

/-- Check all windows after the first two rows. -/
def valid : (n : ℕ) → Row → Row → (Fin n → Row) → Bool
  | 0, _, _, _ => true
  | n + 1, p, r, xs =>
    clockwise p r != clockwise r (xs 0) && valid n r (xs 0) (Fin.tail xs)

/-- With n+1 blocks, the first two rows may be arbitrary. -/
def a : ℕ → ℤ
  | 0 => 4
  | n + 1 => Fintype.card {xs : Fin (n + 2) → Row //
      valid n (xs 0) (Fin.tail xs 0) (Fin.tail (Fin.tail xs))}

private def extensions (n : ℕ) (p r : Row) : ℤ :=
  ∑ xs : Fin n → Row, if valid n p r xs then (1 : ℤ) else 0

private theorem split_rows (n : ℕ) (f : (Fin (n + 1) → Row) → ℤ) :
    ∑ xs, f xs = ∑ r : Row, ∑ ys : Fin n → Row, f (Fin.cons r ys) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Row)).sum_comp f, Fintype.sum_prod_type]
  rfl

private theorem first_block (n : ℕ) :
    a (n + 1) = ∑ p, ∑ r, extensions n p r := by
  rw [a, Fintype.card_subtype, ← sum_boole, split_rows]
  refine sum_congr rfl fun p _ => ?_
  rw [split_rows]
  simp only [Fin.cons_zero, Fin.tail_cons, extensions]

private theorem append_row (n : ℕ) (p r : Row) :
    extensions (n + 1) p r =
      ∑ s : Row, if clockwise p r ≠ clockwise r s then extensions n r s else 0 := by
  unfold extensions
  rw [split_rows]
  simp only [valid, Fin.cons_zero, Fin.tail_cons, Bool.and_eq_true, bne_iff_ne,
    ite_and, sum_ite_irrel, sum_const_zero]

private def ways : ℕ → Bool → ℤ
  | 0, _ => 1
  | n + 1, ordinary => if ordinary then ways n false else 3 * ways n true

/-- After an ordinary face only the unique exceptional continuation is possible.
After an exceptional face the three ordinary continuations are possible. -/
private theorem by_type (n : ℕ) (p r : Row) :
    extensions n p r = ways n (clockwise p r == 1) := by
  induction n generalizing p r with
  | zero => simp [extensions, valid, ways]
  | succ n ih =>
    rw [append_row]
    simp only [ih, ways]
    obtain ⟨a, b⟩ := p
    obtain ⟨c, d⟩ := r
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [Fintype.sum_prod_type, clockwise, rise] <;> ring

private theorem formula (n : ℕ) :
    a (n + 1) = 4 * (3 * ways n true + ways n false) := by
  simp [first_block, by_type, Fintype.sum_prod_type, clockwise, rise]
  ring

theorem initial : a 1 = 16 ∧ a 2 = 24 := by
  rw [formula 0, formula 1]
  decide

theorem recurrence (n : ℕ) : a (n + 3) = 3 * a (n + 1) := by
  rw [formula (n + 2), formula]
  simp [ways]
  ring

end TwoColumns

end RiseRectangles
