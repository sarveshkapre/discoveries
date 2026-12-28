import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Max

/-!
# First occurrences in Neretin's reversal sequence

[OEIS A272728](https://oeis.org/A272728), empirical formula by Danny Rorabaugh.
The first occurrence of height `k-1` is at `2^k-k`. We prove the stronger
fact that the following `k-1` values descend in unit steps all the way to zero.
The argument uses only reflection of the matching set, without a monotonicity
assumption on the underlying sequence.
-/

open Finset

namespace ReversalHeights

/-- A272727 counts coincidences of the preceding prefix with its reverse.
The empty sum gives the seed zero. -/
def mirror (n : ℕ) : ℕ :=
  ∑ i : Fin n, if mirror i = mirror (n - 1 - i.val) then 1 else 0
termination_by n
decreasing_by all_goals have := (‹Fin n›).isLt; omega

private theorem mirror_eq (n : ℕ) :
    mirror n = ∑ i ∈ range n, if mirror i = mirror (n - 1 - i) then 1 else 0 := by
  rw [sum_range]
  exact mirror.eq_1 n

private theorem zero_iff (n : ℕ) : mirror n = 0 ↔ n % 2 = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [mirror_eq, sum_boole, Nat.cast_id, card_eq_zero, filter_eq_empty_iff]
    simp only [mem_range]
    constructor
    · intro h
      by_contra he
      exact @h (n / 2) (by omega) (congrArg mirror (by omega))
    · intro he i hi e
      have ho := ih i hi
      have hp := ih (n - 1 - i) (by omega)
      rw [e] at ho
      omega

/-- The odd-indexed values of the original sequence, starting at `b 0 = 1`. -/
private def b (m : ℕ) : ℕ := mirror (2 * m + 1)

private def matchesAt (m : ℕ) : Finset ℕ :=
  (range m).filter fun i => b i = b (m - 1 - i)

private def height (m : ℕ) : ℕ := (matchesAt m).card

private theorem split_pairs (f : ℕ → ℕ) (m : ℕ) :
    ∑ i ∈ range (2 * m), f i = ∑ i ∈ range m, (f (2 * i) + f (2 * i + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, Nat.add_assoc]

/-- All `m+1` even indices agree. The remaining coincidences are
the ones counted by `matchesAt` on the shorter odd subsequence. -/
private theorem decompose (m : ℕ) : b m = m + 1 + height m := by
  have even (i : ℕ) : mirror (2 * i) = 0 := (zero_iff _).mpr (by omega)
  unfold b
  rw [mirror_eq, sum_range_succ, split_pairs]
  have pairs : (∑ i ∈ range m,
      ((if mirror (2 * i) = mirror (2 * m + 1 - 1 - 2 * i) then 1 else 0) +
       (if mirror (2 * i + 1) = mirror (2 * m + 1 - 1 - (2 * i + 1)) then 1 else 0))) =
      ∑ i ∈ range m, (1 + if b i = b (m - 1 - i) then 1 else 0) := by
    refine sum_congr rfl fun i hi => ?_
    have := mem_range.mp hi
    rw [show 2 * m + 1 - 1 - 2 * i = 2 * (m - i) by omega,
      show 2 * m + 1 - 1 - (2 * i + 1) = 2 * (m - 1 - i) + 1 by omega,
      even, even, if_pos rfl]
    rfl
  rw [pairs, sum_add_distrib, sum_boole]
  simp [height, matchesAt, even, (zero_iff 0).mpr rfl, Nat.add_right_comm]

/-- If `k+1` positions match, the leftmost match is itself at
height at least `k`. This gives the lower bound on first hitting times. -/
private theorem reflect_min {m k : ℕ} (h : k + 1 ≤ height m) :
    ∃ i, k ≤ height i ∧ 2 * i + k + 1 ≤ m := by
  have ne : (matchesAt m).Nonempty := card_pos.mp (show 0 < height m by omega)
  let i := (matchesAt m).min' ne
  have hi : i ∈ matchesAt m := min'_mem _ _
  have sub : matchesAt m ⊆ Icc i (m - 1 - i) := by
    intro j hj
    obtain ⟨hj', hb⟩ := mem_filter.mp hj
    have hjm := mem_range.mp hj'
    have ref : m - 1 - j ∈ matchesAt m := by
      refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
      rw [show m - 1 - (m - 1 - j) = j by omega, hb]
    have h₁ : i ≤ j := min'_le _ _ hj
    have h₂ : i ≤ m - 1 - j := min'_le _ _ ref
    exact mem_Icc.mpr ⟨h₁, by omega⟩
  obtain ⟨hi', hb⟩ := mem_filter.mp hi
  have him := mem_range.mp hi'
  have size := h.trans (card_le_card sub)
  rw [Nat.card_Icc] at size
  rw [decompose, decompose] at hb
  exact ⟨i, by omega, by omega⟩

/-- If the first height `k` occurs at `p` and descends in unit steps,
then `b` is constant on `[p,p+k]` and everything up to its endpoint
is strictly below every later value. -/
private theorem next_descent {p k : ℕ} (first : ∀ m, k ≤ height m → p ≤ m)
    (down : ∀ i ≤ k, height (p + i) = k - i) (j : ℕ) (hj : j ≤ k + 1) :
    height (2 * p + k + 1 + j) = k + 1 - j := by
  have plateau (i : ℕ) (lo : p ≤ i) (hi : i ≤ p + k) : b i = p + k + 1 := by
    have he := down (i - p) (by omega)
    rw [Nat.add_sub_of_le lo] at he
    rw [decompose]
    omega
  have cut (i : ℕ) : b i ≤ p + k + 1 ↔ i ≤ p + k := by
    by_cases h : i < p
    · have h₀ : height i < k := lt_of_not_ge fun he => (not_le.mpr h) (first i he)
      rw [decompose]
      omega
    by_cases h' : i ≤ p + k
    · rw [plateau i (by omega) h']
      omega
    rw [decompose]
    omega
  have reflected : matchesAt (2 * p + k + 1 + j) = Icc (p + j) (p + k) := by
    ext i
    rw [matchesAt, mem_filter, mem_range, mem_Icc]
    constructor
    · rintro ⟨hi, eq⟩
      have same := cut i
      rw [eq, cut] at same
      omega
    · rintro ⟨hi, hi'⟩
      refine ⟨by omega, ?_⟩
      rw [plateau i (by omega) hi', plateau _ (by omega) (by omega)]
  rw [height, reflected, Nat.card_Icc]
  omega

private def start : ℕ → ℕ
  | 0 => 0
  | k + 1 => 2 * start k + k + 1

private theorem records (k : ℕ) :
    (∀ m, k ≤ height m → start k ≤ m) ∧
    (∀ j ≤ k, height (start k + j) = k - j) := by
  induction k with
  | zero => simp [start, height, matchesAt]
  | succ k ih =>
    rw [start]
    refine ⟨?_, next_descent ih.1 ih.2⟩
    intro m hm
    obtain ⟨i, hi, hi'⟩ := reflect_min hm
    have := ih.1 i hi
    omega

private theorem start_eq (k : ℕ) : start k + 1 + (k + 1) = 2 ^ (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [start, Nat.pow_succ 2 (k + 1), ← ih]
    omega

/-- A272728 at its original one-based index, with signed subtraction. -/
def a (n : ℕ) : ℤ := (mirror (2 * n - 1) : ℤ) - n

private theorem successor (m : ℕ) : a (m + 1) = height m := by
  rw [a, show 2 * (m + 1) - 1 = 2 * m + 1 by omega, ← b, decompose]
  omega

/-- The first descent from a record, including both endpoints. -/
theorem descent (k : ℕ) (hk : 1 ≤ k) (i : ℕ) (hi : i < k) :
    a (2 ^ k - k + i) = (k : ℤ) - 1 - i := by
  obtain _ | k := k
  · omega
  have hs := start_eq k
  rw [show 2 ^ (k + 1) - (k + 1) + i = start k + i + 1 by omega,
    successor, (records k).2 i (by omega)]
  omega

/-- Rorabaugh's first occurrence law for every positive `k`. -/
theorem first_occurrence (k : ℕ) (hk : 1 ≤ k) :
    IsLeast {n : ℕ | 1 ≤ n ∧ a n = (k : ℤ) - 1} (2 ^ k - k) := by
  have hit := descent k hk 0 (by omega)
  obtain _ | k := k
  · omega
  have hs := start_eq k
  refine ⟨⟨by omega, by simpa using hit⟩, ?_⟩
  rintro (_ | n) ⟨hn, he⟩
  · omega
  rw [successor] at he
  have := (records k).1 n (by omega)
  omega

end ReversalHeights
