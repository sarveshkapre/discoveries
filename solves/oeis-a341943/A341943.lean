import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Range
import Mathlib.Data.Nat.Nth
import Mathlib.Order.WellFounded
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Fixed points of the run-end permutation A341915

The first column in a binary word is numbered zero. An end in column i
contributes 2^i. The permutation thus reflects the successive bit changes.
-/

namespace RunEnds

open Finset

/-- Column i from the left ends a run iff it is last or the next bit changes. -/
def boundary (n m i : ℕ) : Bool :=
  if i = m then true else n.testBit (m - i) ^^ n.testBit (m - i - 1)

def ends (n : ℕ) : Finset ℕ :=
  (range (n.log2 + 1)).filter fun i => boundary n n.log2 i

/-- A341915, with the empty expansion at zero. -/
def transform (n : ℕ) := if n = 0 then 0 else ∑ i ∈ ends n, 2 ^ i

private lemma read_sum (s : Finset ℕ) (i : ℕ) :
    (∑ j ∈ s, 2 ^ j : ℕ).testBit i = true ↔ i ∈ s := by
  have h : (∑ j ∈ s, 2 ^ j : ℕ).bitIndices.toFinset = s := by
    conv_lhs =>
      rw [← s.sort_toFinset (· ≤ ·), List.sum_toFinset _ (s.sort_nodup _),
        Nat.bitIndices_sum_map_two_pow s.sortedLT_sort, s.sort_toFinset]
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, h]

def Mirrors (n m : ℕ) : Prop :=
  ∀ i < m, n.testBit i = (n.testBit (m - i) ^^ n.testBit (m - i - 1))

theorem fixed_iff_mirrors {n : ℕ} (hn : n ≠ 0) :
    transform n = n ↔ Mirrors n n.log2 := by
  have bits (i : ℕ) : (transform n).testBit i = true ↔
      i ≤ n.log2 ∧ boundary n n.log2 i = true := by
    rw [transform, if_neg hn, read_sum, ends, mem_filter, mem_range, Nat.lt_succ_iff]
  constructor
  · intro fixed i hi
    have e := bits i
    rw [fixed, and_iff_right hi.le, boundary, if_neg hi.ne] at e
    exact Bool.eq_iff_iff.mpr e
  intro h
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Bool.eq_iff_iff, bits]
  rcases lt_trichotomy i n.log2 with hi | rfl | hi
  · rw [and_iff_right hi.le, boundary, if_neg hi.ne, ← h i hi]
  · simp [boundary, Nat.testBit_log2 hn]
  · have small := ((Nat.log2_eq_iff hn).mp rfl).2
    have := Nat.testBit_lt_two_pow (small.trans_le (Nat.pow_le_pow_right (by decide) hi))
    simp [hi.not_ge, this]

private def digit (a : Bool) (i : ℕ) :=
  if i % 3 = 0 then a else if i % 3 = 1 then true else !a

private lemma step (a : Bool) (i : ℕ) :
    digit a (i + 2) = (digit a i ^^ digit a (i + 1)) := by
  unfold digit
  split_ifs <;> first | omega | cases a <;> rfl

/-- Reflect the adjacent pair twice. The interior bits obey a Fibonacci
recurrence over the two-element field. -/
private lemma recurrence {n m : ℕ} (h : Mirrors n m) {i : ℕ} (hi : i + 2 ≤ m) :
    n.testBit (i + 2) = (n.testBit i ^^ n.testBit (i + 1)) := by
  have left := h (m - (i + 1)) (by omega)
  have right := h (m - (i + 2)) (by omega)
  rw [show m - (m - (i + 1)) = i + 1 by omega, Nat.add_sub_cancel] at left
  rw [show m - (m - (i + 2)) = i + 2 by omega, show i + 2 - 1 = i + 1 by omega] at right
  have mid := h (i + 1) (by omega)
  rw [show m - (i + 1) - 1 = m - (i + 2) by omega, left, right] at mid
  revert mid
  cases n.testBit i <;> cases n.testBit (i + 1) <;> cases n.testBit (i + 2) <;> decide

private lemma periodic {n m : ℕ} (h : Mirrors n m) (top : n.testBit m = true) :
    ∀ i ≤ m, n.testBit i = digit (n.testBit 0) i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    match i with
    | 0 => rfl
    | 1 =>
      have left := h 0 (by omega)
      have right := h (m - 1) (by omega)
      rw [Nat.sub_zero, top, right, show m - (m - 1) = 1 by omega] at left
      change n.testBit 1 = true
      rw [show 1 - 1 = (0 : ℕ) by rfl] at left
      revert left
      cases n.testBit 0 <;> cases n.testBit 1 <;> decide
    | i + 2 =>
      rw [recurrence h hi, ih i (by omega) (by omega),
        ih (i + 1) (by omega) (by omega), step]

private def lastOffset (a : Bool) : ℕ := if a then 0 else 2

private lemma length_class {n m : ℕ} (h : Mirrors n m) (top : n.testBit m = true) :
    m % 3 = lastOffset (n.testBit 0) := by
  have dig := periodic h top
  by_cases hm : m = 0
  · subst m
    simp [top, lastOffset]
  have e := h 0 (by omega)
  rw [Nat.sub_zero, top, dig (m - 1) (by omega)] at e
  rw [dig m le_rfl] at top
  generalize n.testBit 0 = a at *
  cases a <;> unfold digit at top e <;> unfold lastOffset <;>
    split_ifs at * <;> first | omega | contradiction

private lemma compatible (a : Bool) {m i : ℕ}
    (r : m % 3 = lastOffset a) (hi : i < m) :
    digit a i = (digit a (m - i) ^^ digit a (m - i - 1)) := by
  cases a <;> simp only [lastOffset, Bool.false_eq_true, if_false, if_true] at r <;>
    unfold digit <;> split_ifs <;> first | omega | rfl

/-- Append 011 to the branch starting with 1, or 110 to the one starting with 6. -/
def branch (a : Bool) : ℕ → ℕ
  | 0 => if a then 1 else 6
  | k + 1 => 8 * branch a k + if a then 3 else 6

def last (a : Bool) (k : ℕ) := 3 * k + lastOffset a

theorem extent (a : Bool) (k : ℕ) :
    2 ^ last a k ≤ branch a k ∧ branch a k < 2 ^ (last a k + 1) := by
  induction k with
  | zero => cases a <;> decide
  | succ k ih =>
    rw [show last a (k + 1) = last a k + 3 by unfold last; omega, branch,
      show last a k + 3 + 1 = last a k + 1 + 3 by omega, pow_add, pow_add _ (_ + 1)]
    split <;> omega

private lemma branch_digit (a : Bool) (k i : ℕ) (hi : i ≤ last a k) :
    (branch a k).testBit i = digit a i := by
  induction k generalizing i with
  | zero =>
    cases a <;> simp [last, lastOffset] at hi
    · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    · subst i
      decide
  | succ k ih =>
    match i with
    | 0 => cases a <;> rw [branch, Nat.testBit_zero] <;> simp [digit] <;> omega
    | 1 => cases a <;> rw [branch, Nat.testBit_succ, Nat.testBit_zero] <;>
        simp [digit] <;> omega
    | 2 =>
      rw [branch, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_zero]
      cases a <;> simp [digit] <;> omega
    | i + 3 =>
      have he : (8 * branch a k + if a then 3 else 6) / 2 / 2 / 2 = branch a k := by
        split <;> omega
      rw [branch, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, he,
        ih i (by unfold last at *; omega)]
      simp [digit]

private lemma log_branch (a : Bool) (k : ℕ) : (branch a k).log2 = last a k :=
  (Nat.log2_eq_iff (ne_of_gt (lt_of_lt_of_le (Nat.two_pow_pos _) (extent a k).1))).mpr
    (extent a k)

theorem branch_fixed (a : Bool) (k : ℕ) : transform (branch a k) = branch a k := by
  apply (fixed_iff_mirrors (ne_of_gt (lt_of_lt_of_le (Nat.two_pow_pos _) (extent a k).1))).mpr
  rw [log_branch]
  intro i hi
  rw [branch_digit _ _ _ hi.le, branch_digit _ _ _ (by omega), branch_digit _ _ _ (by omega)]
  exact compatible a (by cases a <;> unfold last lastOffset <;> simp) hi

theorem classification (n : ℕ) :
    transform n = n ↔ n = 0 ∨ ∃ (a : Bool) (k : ℕ), n = branch a k := by
  constructor
  · intro h
    by_cases hn : n = 0
    · exact Or.inl hn
    have mirror := (fixed_iff_mirrors hn).mp h
    have len := length_class mirror (Nat.testBit_log2 hn)
    let a := n.testBit 0
    let k := n.log2 / 3
    have hl : last a k = n.log2 := by unfold last a k; omega
    refine Or.inr ⟨a, k, Nat.eq_of_testBit_eq fun i => ?_⟩
    by_cases hi : i ≤ n.log2
    · exact (periodic mirror (Nat.testBit_log2 hn) i hi).trans
        (branch_digit a k i (by omega)).symm
    · have hu := ((Nat.log2_eq_iff hn).mp rfl).2
      rw [Nat.testBit_lt_two_pow (hu.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow ((extent a k).2.trans_le (Nat.pow_le_pow_right (by decide)
          (by omega)))]
  · rintro (rfl | ⟨a, k, rfl⟩)
    · rfl
    · exact branch_fixed a k

/-- Zero-based enumeration, keeping the exceptional zero in the list. -/
def listing : ℕ → ℕ
  | 0 => 0
  | j + 1 => branch (decide (j % 2 = 0)) (j / 2)

theorem odd (k : ℕ) : listing (2 * k + 1) = branch true k := by
  rw [listing, show 2 * k / 2 = k by omega, show 2 * k % 2 = 0 by omega]
  rfl

theorem even (k : ℕ) : listing (2 * k + 2) = branch false k := by
  rw [listing, show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega]
  rfl

theorem increasing : StrictMono listing := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero => decide
  | succ n =>
    have h (a b : Bool) (k l : ℕ) (hl : last a k < last b l) :
        branch a k < branch b l :=
      (extent a k).2.trans_le ((Nat.pow_le_pow_right (by decide) hl).trans (extent b l).1)
    rcases (show ∃ k, n = 2 * k ∨ n = 2 * k + 1 from ⟨n / 2, by omega⟩) with ⟨k, e | e⟩
    · subst n
      rw [odd, even]
      exact h _ _ _ _ (by simp [last, lastOffset])
    · subst n
      rw [even, show 2 * k + 1 + 1 + 1 = 2 * (k + 1) + 1 by omega, odd]
      exact h _ _ _ _ (by simp [last, lastOffset]; omega)

theorem enumerates : listing = Nat.nth fun n => transform n = n := by
  have r : Set.range listing = Set.ofPred fun n => transform n = n := by
    ext n
    change (∃ j, listing j = n) ↔ transform n = n
    constructor
    · rintro ⟨_ | j, rfl⟩
      · rfl
      · exact branch_fixed _ _
    rw [classification]
    rintro (rfl | ⟨a, k, rfl⟩)
    · exact ⟨0, rfl⟩
    · cases a
      · exact ⟨_, even k⟩
      · exact ⟨_, odd k⟩
  have inf := Set.infinite_range_of_injective increasing.injective
  rw [r] at inf
  exact (increasing.range_inj (Nat.nth_strictMono inf)).mp
    (r.trans (Nat.range_nth_of_infinite inf).symm)

theorem laws (k : ℕ) :
    listing (2 * k + 3) = 8 * listing (2 * k + 1) + 3 ∧
    listing (2 * k + 4) = 8 * listing (2 * k + 2) + 6 := by
  rw [show 2 * k + 3 = 2 * (k + 1) + 1 by omega, odd, odd,
    show 2 * k + 4 = 2 * (k + 1) + 2 by omega, even, even]
  exact ⟨rfl, rfl⟩

end RunEnds
