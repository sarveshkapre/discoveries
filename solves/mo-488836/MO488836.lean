import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# When the in-place sweep has the proposed generating function (MO 488836)

Both vector slots and sweep numbers start at zero. Mask entry a t is the
question's a(t+1). A full finite run uses m-1 sweeps and reads slots < m.
-/

namespace GapSweeps

open Finset PowerSeries

abbrev Mask := ℕ → Bool
abbrev Vec := ℕ → ℤ
abbrev Series := PowerSeries ℤ

variable {a : Mask} {i j m t n : ℕ}

def Separated (a : Mask) := ∀ t, a t = true → a (t + 1) = false

/-- Read the updated left neighbor, just as in the ascending inner loop. -/
def sweep (a : Mask) (i : ℕ) (v : Vec) : Vec
  | 0 => v 0
  | j + 1 => v (j + 1) + if i ≤ j ∧ a (j - i) then sweep a i v j else 0

def run (a : Mask) : ℕ → Vec
  | 0 => fun _ => 1
  | i + 1 => sweep a i (run a i)

def output (a : Mask) (m : ℕ) := run a (m - 1)

/-- The loop never writes slots at or before i during sweep i. -/
lemma frozen (a : Mask) (v : Vec) (h : j ≤ i) : sweep a i v j = v j := by
  cases j with
  | zero => rfl
  | succ j => rw [sweep, if_neg (by omega), add_zero]

theorem final (a : Mask) (h : j < m) : output a m j = run a j j := by
  have eq (k : ℕ) (hk : j ≤ k) : run a k j = run a j j := by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k e ih => rw [run, frozen _ _ e, ih]
  exact eq _ (by omega)

/-- Offset from the first slot still changing. -/
def diagonal (a : Mask) (i t : ℕ) := run a i (i + t)

private lemma previous (h : Separated a) (hm : a t = true) (v : Vec) (i : ℕ) :
    sweep a i v (i + t) = v (i + t) := by
  cases t with
  | zero => exact frozen a v le_rfl
  | succ t =>
    have he : a t = false := by
      cases e : a t with
      | false => rfl
      | true => exact (by rw [h t e] at hm; contradiction)
    rw [← Nat.add_assoc, sweep, Nat.add_sub_cancel_left, he, if_neg (by simp), add_zero]

lemma diagonal_step (h : Separated a) (n t : ℕ) :
    diagonal a (n + 1) t =
      diagonal a n (t + 1) + if a t then diagonal a n t else 0 := by
  unfold diagonal
  rw [run, show n + 1 + t = n + t + 1 by omega, sweep, Nat.add_sub_cancel_left,
    Nat.add_assoc]
  simp only [and_iff_right (Nat.le_add_right n t)]
  cases e : a t with
  | false => simp
  | true => simp only [if_true, previous h e]

/-- The comparison recurrence ignores updates earlier in the same sweep. -/
def count (a : Mask) : ℕ → Vec
  | 0 => fun _ => 1
  | n + 1 => fun t => count a n (t + 1) + if a t then count a n t else 0

lemma exact_count (h : Separated a) (n t : ℕ) : diagonal a n t = count a n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [diagonal_step h, count, ih, ih]

/-! ## A finite generating function for the comparison recurrence -/

def geom : Series := PowerSeries.mk fun _ => 1

lemma expand : geom = 1 + X * geom := by
  ext n
  cases n with
  | zero => simp [geom, coeff_zero_eq_constantCoeff]
  | succ n =>
    rw [map_add, coeff_one, if_neg (by omega), coeff_succ_X_mul, zero_add]
    simp [geom]

theorem inverse : ((1 : Series) - X) * geom = 1 := by
  rw [sub_mul, one_mul, sub_eq_iff_eq_add]
  exact expand

/-- Number of marks in the r positions starting at offset t. -/
def rank (a : Mask) (t r : ℕ) := ∑ j ∈ range r, if a (t + j) then 1 else 0

theorem rank_head (a : Mask) (t r : ℕ) :
    rank a t (r + 1) = rank a (t + 1) r + if a t then 1 else 0 := by
  unfold rank
  rw [sum_range_succ', Nat.add_zero]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [show t + (i + 1) = t + 1 + i by omega]

/-- A mark j steps away contributes X^j times one geometric factor
for every mark up through it. The outside shift to X^(j+1) comes later. -/
noncomputable def series (a : Mask) (t l : ℕ) : Series :=
  ∑ j ∈ range l, if a (t + j) then X ^ j * geom ^ rank a t (j + 1) else 0

private lemma split_first (a : Mask) (t l : ℕ) :
    series a t (l + 1) =
      if a t then geom * (1 + X * series a (t + 1) l) else X * series a (t + 1) l := by
  unfold series
  rw [sum_range_succ', Nat.add_zero, pow_zero, one_mul]
  have e (j : ℕ) : t + (j + 1) = t + 1 + j := by omega
  cases h : a t with
  | false =>
    simp only [Bool.false_eq_true, if_false, add_zero, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [rank_head, h, e]
    split <;> simp [pow_succ']
    ring
  | true =>
    simp only [if_true, mul_add, mul_one, mul_sum]
    rw [add_comm]
    congr 1
    · rw [rank_head, h]
      simp [rank]
    · refine sum_congr rfl fun j _ => ?_
      rw [rank_head, h, e]
      split <;> simp [pow_succ']
      ring

private lemma unfold_series (a : Mask) (t l : ℕ) :
    series a t (l + 1) =
      X * series a (t + 1) l + if a t then 1 + X * series a t (l + 1) else 0 := by
  rw [split_first]
  cases h : a t with
  | false => simp
  | true =>
    simp only [if_true]
    have e := congrArg (fun p : Series => p * (1 + X * series a (t + 1) l)) expand
    exact e.trans (by ring)

theorem difference (a : Mask) (t : ℕ) (h : n < m) :
    count a (n + 1) t - count a n t = coeff n (series a t m) := by
  induction n generalizing m t with
  | zero =>
    cases m with
    | zero => omega
    | succ l =>
      rw [unfold_series]
      cases ha : a t <;> simp [count, ha, coeff_zero_eq_constantCoeff]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ l =>
      rw [unfold_series, map_add, coeff_succ_X_mul, ← ih (t + 1) (by omega), count]
      have hd := ih (m := l + 1) t (by omega)
      cases ha : a t with
      | false =>
        simp only [Bool.false_eq_true, if_false, map_zero, add_zero]
        rw [count]
        simp [ha]
      | true =>
        simp only [ha, if_true, map_add, coeff_succ_X_mul, coeff_one, Nat.succ_ne_zero,
          if_false, zero_add, ← hd]
        have hc : count a (n + 1) t = count a n (t + 1) + count a n t := by
          rw [count]
          simp [ha]
        linarith

/-- The original one-based powers. A mark at index j represents b(k)=j+1,
where k is rank a 0 (j+1). -/
noncomputable def target (a : Mask) (l : ℕ) : Series :=
  ∑ j ∈ range l, if a j then X ^ (j + 1) * geom ^ rank a 0 (j + 1) else 0

lemma shift (a : Mask) (l : ℕ) : target a l = X * series a 0 l := by
  rw [target, series, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [Nat.zero_add]
  split <;> simp [pow_succ', mul_assoc]

/-- For any truncation including all terms of order ≤ n, the nth coefficient
agrees with the final difference between one-based positions n+1 and n. -/
theorem coefficient (h : Separated a) (hn : 0 < n) (hm : n < m) (l : ℕ) (hl : n ≤ l) :
    output a m n - output a m (n - 1) = coeff n (target a l) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.succ_sub_one, final a hm, final a (by omega), shift, coeff_succ_X_mul]
    exact (congrArg₂ (· - ·) (exact_count h (n + 1) 0) (exact_count h n 0)).trans
      (difference a 0 hl)

/-! ## The gap condition is also necessary -/

private lemma sweep_ge (a : Mask) (i : ℕ) {v : Vec} (hv : ∀ j, 1 ≤ v j)
    (j : ℕ) : v j ≤ sweep a i v j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    rw [sweep]
    have := hv j
    split <;> omega

private lemma positive (a : Mask) (n j : ℕ) : 1 ≤ run a n j := by
  induction n generalizing j with
  | zero => exact le_rfl
  | succ n ih => exact le_trans (ih j) (sweep_ge a n ih j)

private lemma lower_step (a : Mask) (n t : ℕ) :
    diagonal a n (t + 1) + (if a t then diagonal a n t else 0) ≤
      diagonal a (n + 1) t := by
  unfold diagonal
  rw [run, show n + 1 + t = n + t + 1 by omega, sweep, Nat.add_sub_cancel_left,
    Nat.add_assoc]
  simp only [and_iff_right (Nat.le_add_right n t)]
  split
  · exact add_le_add le_rfl (sweep_ge _ _ (positive a n) _)
  · exact le_rfl

private theorem lower (a : Mask) (n t : ℕ) : count a n t ≤ diagonal a n t := by
  induction n generalizing t with
  | zero => exact le_rfl
  | succ n ih =>
    refine le_trans ?_ (lower_step a n t)
    simp only [count]
    split
    · exact add_le_add (ih _) (ih _)
    · exact add_le_add (ih _) le_rfl

private lemma extra (h : a t = true) (h' : a (t + 1) = true) :
    count a 1 (t + 1) < diagonal a 1 (t + 1) := by
  have h₀ := sweep_ge a 0 (positive a 0) t
  change 1 ≤ sweep a 0 (run a 0) t at h₀
  unfold diagonal
  rw [show 1 + (t + 1) = t + 1 + 1 by omega, run, sweep, sweep]
  simp only [Nat.zero_le, Nat.sub_zero, h, h', and_self, if_true, count]
  change (1 : ℤ) + 1 < 1 + (1 + sweep a 0 (run a 0) t)
  omega

private theorem propagate (a : Mask) (n t : ℕ)
    (h : count a n t < diagonal a n t) :
    count a (n + t) 0 < diagonal a (n + t) 0 := by
  induction t generalizing n with
  | zero => exact h
  | succ t ih =>
    rw [show n + (t + 1) = n + 1 + t by omega]
    apply ih
    refine lt_of_lt_of_le ?_ (lower_step a n t)
    simp only [count]
    split
    · exact add_lt_add_of_lt_of_le h (lower a n t)
    · exact add_lt_add_of_lt_of_le h le_rfl

def Correct (a : Mask) (m : ℕ) :=
  ∀ n, 0 < n → n < m →
    output a m n - output a m (n - 1) = coeff n (target a (m - 1))

private lemma agree (h : Correct a m) (hn : n < m) :
    diagonal a n 0 = count a n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hd := h (n + 1) (by omega) hn
    rw [Nat.succ_sub_one, final a hn, final a (by omega), shift, coeff_succ_X_mul,
      ← difference a 0 (by omega)] at hd
    change diagonal a (n + 1) 0 - diagonal a n 0 = _ at hd
    rw [ih (by omega)] at hd
    linarith

theorem necessary (h : Correct a m) (ht : t + 2 < m) (ha : a t = true) :
    a (t + 1) = false := by
  cases hb : a (t + 1) with
  | false => rfl
  | true =>
    have hs := propagate a 1 (t + 1) (extra ha hb)
    rw [agree h (by omega)] at hs
    exact (lt_irrefl _ hs).elim

theorem iff_gap (a : Mask) : (∀ m, Correct a m) ↔ Separated a := by
  constructor
  · intro h t ha
    exact necessary (t := t) (h (t + 3)) (by omega) ha
  · intro h m n hn hm
    exact coefficient h hn hm _ (by omega)

/-- An equivalent indexing by marked positions. rank a 0 (j+1) is exactly
the number of marks up to and including the mark at position j+1. -/
def marks (a : Mask) (l : ℕ) := (range l).filter fun j => a j = true

theorem by_position (a : Mask) (l : ℕ) :
    target a l = ∑ j ∈ marks a l, X ^ (j + 1) * geom ^ (marks a (j + 1)).card := by
  have r (k : ℕ) : rank a 0 k = (marks a k).card := by
    simp [rank, marks]
  simp only [target, r, marks, sum_filter]

theorem denominators (k : ℕ) : (1 - X : Series) ^ k * geom ^ k = 1 := by
  rw [← mul_pow, inverse, one_pow]

private lemma restrict_sweep {b : Mask} {v u : Vec}
    (ha : ∀ j, j + 1 < m → a j = b j) (hv : ∀ j, j < m → v j = u j)
    (i j : ℕ) (hj : j < m) : sweep a i v j = sweep b i u j := by
  induction j with
  | zero => exact hv _ hj
  | succ j ih =>
    rw [sweep, sweep, hv _ hj, ha _ (by omega), ih (by omega)]

private lemma restrict_run {b : Mask} (ha : ∀ j, j + 1 < m → a j = b j)
    (i j : ℕ) (hj : j < m) : run a i j = run b i j := by
  induction i generalizing j with
  | zero => rfl
  | succ i ih => exact restrict_sweep ha ih i j hj

private lemma restrict_target {b : Mask} (ha : ∀ j, j + 1 < m → a j = b j) :
    target a (m - 1) = target b (m - 1) := by
  have e (l : ℕ) (hl : l < m) : marks a l = marks b l := by
    ext j
    simp only [marks, mem_filter, mem_range]
    by_cases h : j < l
    · rw [ha j (by omega)]
    · simp [h]
  rw [by_position, by_position]
  by_cases hm : m = 0
  · subst m
    simp [marks]
  rw [e _ (by omega)]
  refine sum_congr rfl fun j hj => ?_
  have h := mem_range.mp (mem_filter.mp hj).1
  rw [e _ (by omega)]

/-- At a given size, only the first m-1 bits matter. -/
theorem finite_criterion (a : Mask) (m : ℕ) :
    Correct a m ↔ ∀ t, t + 2 < m → a t = true → a (t + 1) = false := by
  refine ⟨fun h _ ht => necessary h ht, fun h => ?_⟩
  let b : Mask := fun j => if j + 1 < m then a j else false
  have e : ∀ j, j + 1 < m → a j = b j := fun j hj => (if_pos hj).symm
  have hb : Separated b := by
    intro t ht
    by_cases l : t + 2 < m
    · rw [← e t (by omega)] at ht
      rw [← e (t + 1) l, h t l ht]
    · exact if_neg l
  intro n hn hm
  unfold output
  rw [restrict_run e _ _ hm, restrict_run e _ _ (by omega), restrict_target e]
  exact coefficient hb hn hm _ (by omega)

end GapSweeps
