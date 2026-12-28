import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# The left edge of Nagel's triangle

A318301 and A005321. Column supports encode binary matrices. Row
inclusion - exclusion gives a transfer operator on functions of the
number of available rows. A weighted first difference relates the transfer to the diagonal.
-/

open Finset

namespace FishburnEdge

/-- A column stores the indices of its ones. -/
abbrev Board (n : ℕ) := Fin n → Finset (Fin n)

/-- Upper triangular, with neither zero columns nor zero rows. -/
def Valid {n : ℕ} (a : Board n) : Prop :=
  (∀ j, (a j).Nonempty ∧ ∀ i ∈ a j, i ≤ j) ∧ ∀ i, ∃ j, i ∈ a j

noncomputable def fishburn (n : ℕ) : ℤ := by
  classical
  exact ↑(Fintype.card {a : Board n // Valid a})

private theorem indicators {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∏ i, if p i then (1 : ℤ) else 0) = if ∀ i, p i then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [hi])

private def sign (b : Bool) : ℤ := if b then 1 else -1

private def prefixSet {n : ℕ} (b : Fin n → Bool) (j : Fin n) :=
  univ.filter fun i => i ≤ j ∧ b i = true

private def column {n : ℕ} (b : Fin n → Bool) (j : Fin n) (s : Finset (Fin n)) : ℤ := by
  classical
  exact if s.Nonempty ∧ s ⊆ prefixSet b j then 1 else 0

private theorem column_sum {n : ℕ} (b : Fin n → Bool) (j : Fin n) :
    ∑ s, column b j s = 2 ^ (prefixSet b j).card - 1 := by
  classical
  let t := prefixSet b j
  have h : ∀ s, column b j s = (if s ⊆ t then (1 : ℤ) else 0) -
      (if s = ∅ then 1 else 0) := by
    intro s
    by_cases e : s = ∅
    · simp [e, column]
    · simp [column, nonempty_iff_ne_empty, e, t]
  have ht : univ.filter (fun s => s ⊆ t) = t.powerset := by ext; simp
  simp_rw [h]
  rw [sum_sub_distrib, sum_boole, ht, card_powerset]
  simp [t]

private def contribution {n : ℕ} (a : Board n) (i : Fin n) (b : Bool) : ℤ :=
  if (∃ j, i ∈ a j) → b = true then sign b else 0

private theorem cancellation {n : ℕ} (a : Board n) (i : Fin n) :
    ∑ b, contribution a i b = if ∃ j, i ∈ a j then 1 else 0 := by
  by_cases h : ∃ j, i ∈ a j <;> simp [contribution, h, sign]

private theorem compatibility {n : ℕ} (a : Board n) (b : Fin n → Bool) :
    (∀ j, (a j).Nonempty ∧ a j ⊆ prefixSet b j) ↔
      (∀ j, (a j).Nonempty ∧ ∀ i ∈ a j, i ≤ j) ∧
      (∀ i, (∃ j, i ∈ a j) → b i = true) := by
  simp only [Finset.subset_iff, prefixSet, mem_filter, mem_univ, true_and]
  constructor
  · exact fun h => ⟨fun j => ⟨(h j).1, fun i hi => ((h j).2 hi).1⟩,
      fun i ⟨j, hj⟩ => ((h j).2 hj).2⟩
  · exact fun ⟨h, e⟩ j => ⟨(h j).1, fun i hi => ⟨(h j).2 i hi, e i ⟨j, hi⟩⟩⟩

private theorem sieve {n : ℕ} (a : Board n) [Decidable (Valid a)] :
    (∑ b : Fin n → Bool, (∏ i, sign (b i)) * ∏ j, column b j (a j)) =
    if Valid a then 1 else 0 := by
  classical
  have h (b : Fin n → Bool) :
      (∏ i, sign (b i)) * ∏ j, column b j (a j) =
      if ∀ j, (a j).Nonempty ∧ ∀ i ∈ a j, i ≤ j then
        ∏ i, contribution a i (b i) else 0 := by
    have aux (i : Fin n) : contribution a i (b i) = sign (b i) *
        (if (∃ j, i ∈ a j) → b i = true then 1 else 0) := by
      simp [contribution, mul_ite]
    simp_rw [column, indicators, compatibility, aux, prod_mul_distrib, indicators]
    by_cases h : ∀ j, (a j).Nonempty ∧ ∀ i ∈ a j, i ≤ j
    · rw [if_pos h]
      simp only [and_iff_right h]
      split_ifs <;> rfl
    · simp only [h, false_and, if_false, mul_zero]
  simp_rw [h]
  rw [← ite_sum_zero, ← Fintype.prod_sum]
  simp_rw [cancellation, indicators]
  by_cases h : ∀ j, (a j).Nonempty ∧ ∀ i ∈ a j, i ≤ j
  · unfold Valid
    rw [if_pos h]
    simp only [and_iff_right h]
    split_ifs <;> rfl
  · simp [Valid, h]

/-- Signed count with m initial rows always available. -/
def count (n m : ℕ) : ℤ :=
  ∑ b : Fin n → Bool, (∏ i, sign (b i)) * ∏ j, (2 ^ (m + (prefixSet b j).card) - 1)

theorem count_zero (n : ℕ) : count n 0 = fishburn n := by
  classical
  unfold count fishburn
  simp_rw [zero_add, ← column_sum, Fintype.prod_sum, mul_sum]
  rw [sum_comm]
  simp_rw [sieve]
  rw [sum_boole, Fintype.card_subtype]

private theorem prefix_size {n : ℕ} (b : Fin n → Bool) (x : Bool) (j : Fin n) :
    (prefixSet (Fin.cons x b) j.succ).card =
      (if x then 1 else 0) + (prefixSet b j).card := by
  unfold prefixSet
  simp only [card_eq_sum_ones, sum_filter, Fin.sum_univ_succ, Fin.zero_le, true_and, Fin.cons_zero,
    Fin.cons_succ, Fin.succ_le_succ_iff]

private theorem prefix_top {n : ℕ} (b : Fin n → Bool) (x : Bool) :
    (prefixSet (Fin.cons x b) 0).card = if x then 1 else 0 := by
  unfold prefixSet
  rw [card_eq_sum_ones, sum_filter, Fin.sum_univ_succ]
  simp

private theorem first_column (n m : ℕ) :
    count (n + 1) m = (2 ^ (m + 1) - 1) * count n (m + 1) - (2 ^ m - 1) * count n m := by
  have split (f : (Fin (n + 1) → Bool) → ℤ) :
      ∑ b, f b = ∑ x : Bool, ∑ y : Fin n → Bool, f (Fin.cons x y) := by
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp f, Fintype.sum_prod_type]
    rfl
  unfold count
  rw [split, Fintype.sum_bool]
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    prefix_top, prefix_size, sign, Bool.false_eq_true, if_false, if_true, ← add_assoc,
    add_zero, mul_sum]
  rw [← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- Offsets are measured from the diagonal. Increasing k moves one
step down and one to the right in the original triangle. -/
private def cell : ℕ → ℕ → ℕ → ℤ
  | d, 0, m => count d m
  | d, k + 1, m => 2 * cell (d + 1) k m - cell d k m

private theorem transfer (d k m : ℕ) :
    cell (d + 1) k m = (2 ^ (m + 1) - 1) * cell d k (m + 1) - (2 ^ m - 1) * cell d k m := by
  induction k generalizing d with
  | zero => exact first_column d m
  | succ k ih =>
    simp only [cell]
    rw [ih (d + 1), ih d]
    ring

private theorem count_empty (m : ℕ) : count 0 m = 1 := by simp [count]

/-- The diagonal transfer is twice the column transfer minus the identity.
Taking a weighted first difference recovers ordinary column counts. -/
private theorem difference (k m : ℕ) :
    count (k + 1) (m + 1) = 2 ^ (m + 1) * (2 * cell 0 k (m + 1) - cell 0 k m) := by
  induction k generalizing m with
  | zero =>
    rw [first_column]
    simp only [cell, count_empty, pow_succ]
    ring
  | succ k ih =>
    rw [first_column, ih (m + 1), ih m, cell, cell, transfer, transfer]
    ring

private theorem boundary (k : ℕ) : count (k + 2) 0 = 2 * cell 0 (k + 1) 0 := by
  rw [first_column, difference, cell, transfer]
  ring

private def nextRow (n : ℕ) (r : ℕ → ℤ) : ℕ → ℤ
  | 0 => ∑ i ∈ range n, r i
  | k + 1 => 2 * nextRow n r k - r k

/-- Only entries on or below the diagonal are used. -/
def triangle : ℕ → ℕ → ℤ
  | 0 => fun _ => 1
  | n + 1 => nextRow (n + 1) (triangle n)

private theorem adjacent (n k : ℕ) :
    triangle (n + 1) (k + 1) = 2 * triangle (n + 1) k - triangle n k := by
  rw [triangle, nextRow]

/-- The original sum definition of A318301. -/
theorem row_sum (n k : ℕ) (h : k ≤ n + 1) :
    triangle (n + 1) k =
      ∑ i ∈ range k, triangle (n + 1) i + ∑ i ∈ Ico k (n + 1), triangle n i := by
  induction k with
  | zero => simp [triangle, nextRow]
  | succ k ih =>
    rw [sum_range_succ, adjacent]
    have eq := ih (by omega)
    rw [sum_eq_sum_Ico_succ_bot (show k < n + 1 by omega)] at eq
    rw [eq]
    ring

private theorem double_last (n : ℕ) :
    triangle (n + 2) 0 = 2 * triangle (n + 1) (n + 1) := by
  rw [row_sum _ _ (Nat.zero_le _), ← range_eq_Ico, sum_range_succ,
    row_sum n (n + 1) le_rfl]
  simp
  ring

private theorem cells (n k : ℕ) (h : k ≤ n) : triangle n k = cell (n - k) k 0 := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp [triangle, cell, count_empty]
  | succ n ih =>
    induction k with
    | zero =>
      rw [Nat.sub_zero, cell]
      cases n with
      | zero =>
        rw [first_column]
        simp [triangle, nextRow, count_empty]
      | succ n =>
        rw [boundary, double_last, ih _ le_rfl, Nat.sub_self]
    | succ k hk =>
      rw [adjacent, hk (by omega), ih k (by omega), Nat.add_sub_add_right,
        show n + 1 - k = n - k + 1 by omega, cell]

/-- Nagel's proposed identity, including the empty matrix. -/
theorem left_edge (n : ℕ) : triangle n 0 = fishburn n := by
  rw [cells n 0 (Nat.zero_le _), Nat.sub_zero, cell, count_zero]

end FishburnEdge
