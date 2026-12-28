import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Count
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Fib.Basic

/-!
# Fibonacci records in Sigrist's iterated ordinal transform (A327616)

At each prefix, 1 is a most frequent letter and the support is an initial
interval. The ordinal transform exchanges these two statistics. The binary
addresses of new records and ones then satisfy a two-state recursion.

Positions within a list start at zero. The OEIS position is one greater.
-/

namespace OrdinalRows

open Finset

abbrev Row := List ℕ

variable {s u : Row} {n i j k x : ℕ}

/-- Replace each entry by its occurrence number up to that point. -/
def ordinal (s : Row) : Row :=
  List.reverseRecOn (motive := fun _ => Row) s []
    (fun l a transformed => transformed ++ [l.count a + 1])

@[simp] lemma ordinal_nil : ordinal [] = [] := by simp [ordinal]

@[simp] lemma ordinal_snoc (s : Row) (x : ℕ) :
    ordinal (s ++ [x]) = ordinal s ++ [s.count x + 1] := by
  unfold ordinal
  rw [List.reverseRecOn_concat]

@[simp] lemma length_ordinal (s : Row) : (ordinal s).length = s.length := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih => simp [ih]

lemma take_ordinal (s : Row) (i : ℕ) : (ordinal s).take i = ordinal (s.take i) := by
  induction s using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [ordinal_snoc]
    by_cases h : i ≤ l.length
    · rw [List.take_append_of_le_length (by simpa using h),
        List.take_append_of_le_length h, ih]
    · rw [List.take_of_length_le (by simp; omega),
        List.take_of_length_le (by simp; omega), ordinal_snoc]

private def column (s : Row) (k : ℕ) := s.toFinset.filter (fun a => 0 < k ∧ k ≤ s.count a)

private lemma column_snoc (s : Row) (a k : ℕ) :
    column (s ++ [a]) k =
      if s.count a + 1 = k then insert a (column s k) else column s k := by
  ext x
  by_cases h : x = a
  · subst x
    have e : a ∈ s ↔ 0 < s.count a := List.count_pos_iff.symm
    split <;> simp [column, List.count_append, -List.count_pos_iff, e] <;> omega
  · have ha : a ≠ x := Ne.symm h
    split <;> simp [column, h, ha, List.count_append]

private lemma rank_count (s : Row) (k : ℕ) :
    (ordinal s).count k = (column s k).card := by
  induction s using List.reverseRecOn with
  | nil => simp [column]
  | append_singleton l a ih =>
    rw [ordinal_snoc, List.count_append, ih, column_snoc]
    split
    next he =>
      rw [card_insert_of_notMem (by simp [column]; omega)]
      simp [he]
    next he => simp [he]

private lemma count_ones (s : Row) : (ordinal s).count 1 = s.toFinset.card := by
  rw [rank_count]
  congr 1
  exact filter_true_of_mem (fun x h => ⟨by decide, List.count_pos_iff.mpr (List.mem_toFinset.mp h)⟩)

private def Dominant (s : Row) := ∀ x, s.count x ≤ s.count 1

private lemma ordinal_dominant (s : Row) : Dominant (ordinal s) := by
  intro x
  rw [count_ones, rank_count]
  exact card_filter_le _ _

private lemma support (h : Dominant s) :
    (ordinal s).toFinset = Icc 1 (s.count 1) := by
  ext k
  rw [List.mem_toFinset, ← List.count_pos_iff, rank_count, card_pos, mem_Icc]
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨hp, hl⟩ := (mem_filter.mp hx).2
    exact ⟨hp, hl.trans (h x)⟩
  · rintro ⟨hp, hl⟩
    refine ⟨1, mem_filter.mpr ⟨?_, hp, hl⟩⟩
    rw [List.mem_toFinset, ← List.count_pos_iff]
    omega

/-- Rows 1 through n+1, concatenated. The second row is [1]. -/
def stage : ℕ → Row
  | 0 => [1]
  | n + 1 => stage n ++ ordinal (stage n)

@[simp] lemma size (n : ℕ) : (stage n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [stage, List.length_append, length_ordinal, ih, pow_succ]; omega

def part (n i : ℕ) := (stage n).take i

lemma left (h : i ≤ 2 ^ n) : part (n + 1) i = part n i := by
  unfold part
  rw [stage, List.take_append_of_le_length (by simpa)]

lemma right (n i : ℕ) : part (n + 1) (2 ^ n + i) = stage n ++ ordinal (part n i) := by
  unfold part
  rw [stage, List.take_append, List.take_of_length_le (by simp), size,
    Nat.add_sub_cancel_left, take_ordinal]

lemma whole (n : ℕ) : part n (2 ^ n) = stage n := by simp [part, List.take_of_length_le]

private lemma dominant (n i : ℕ) : Dominant (part n i) := by
  induction n generalizing i with
  | zero =>
    intro x
    cases i <;> simp [part, stage, List.count_cons]
    split <;> decide
  | succ n ih =>
    by_cases h : i ≤ 2 ^ n
    · rw [left h]
      exact ih _
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ^ n ≤ i by omega)
      have a := ih (2 ^ n)
      rw [whole] at a
      rw [right]
      intro x
      rw [List.count_append, List.count_append]
      exact Nat.add_le_add (a x) (ordinal_dominant _ x)

def ones (n i : ℕ) := (part n i).count 1

def height (n i : ℕ) := (part n i).toFinset.card

private lemma union_interval (a b : ℕ) : Icc 1 a ∪ Icc 1 b = Icc 1 (max a b) := by
  ext j
  simp only [mem_union, mem_Icc]
  omega

lemma right_ones (n i : ℕ) :
    ones (n + 1) (2 ^ n + i) = ones n (2 ^ n) + height n i := by
  unfold ones height
  rw [right, whole, List.count_append, count_ones]

private lemma total (n : ℕ) :
    (stage n).toFinset = Icc 1 (Nat.fib (n + 1)) ∧
    (stage n).count 1 = Nat.fib (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := dominant n (2 ^ n)
    rw [whole] at h
    have hf : Nat.fib (n + 1) ≤ Nat.fib (n + 2) := by rw [Nat.fib_add_two]; omega
    rw [stage, List.toFinset_append, support h, List.count_append, count_ones,
      ih.1, ih.2, union_interval, max_eq_right hf, Nat.card_Icc, Nat.fib_add_two (n := n + 1)]
    rw [Nat.add_sub_cancel, add_comm (Nat.fib (n + 2))]
    exact ⟨rfl, rfl⟩

theorem row_support (n : ℕ) :
    (ordinal (stage n)).toFinset = Icc 1 (Nat.fib (n + 2)) := by
  have h := dominant n (2 ^ n)
  rw [whole] at h
  rw [support h, (total n).2]

lemma right_height (n i : ℕ) :
    height (n + 1) (2 ^ n + i) = max (Nat.fib (n + 1)) (ones n i) := by
  unfold height ones
  rw [right, List.toFinset_append, (total n).1, support (dominant n i),
    union_interval, Nat.card_Icc]
  omega

lemma interval (n i : ℕ) : (part n i).toFinset = Icc 1 (height n i) := by
  induction n generalizing i with
  | zero =>
    cases i with
    | zero => decide
    | succ i =>
      have e : part 0 (i + 1) = [1] := by simp [part, stage]
      unfold height
      rw [e]
      decide
  | succ n ih =>
    by_cases h : i ≤ 2 ^ n
    · unfold height
      rw [left h]
      exact ih i
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ^ n ≤ i by omega)
      rw [right_height, right, List.toFinset_append, support (dominant n j), (total n).1,
        union_interval]
      rfl

/-! ## Zero-based positions of first occurrences and ones -/

def New (n i : ℕ) := i < 2 ^ n ∧ height n i < height n (i + 1)

def Single (n i : ℕ) := i < 2 ^ n ∧ ones n i < ones n (i + 1)

lemma new_left (hi : i < 2 ^ n) : New (n + 1) i ↔ New n i := by
  have h : i < 2 ^ (n + 1) := by rw [pow_succ]; omega
  simp only [New, h, hi, true_and, height, left hi.le, left hi]

lemma single_left (hi : i < 2 ^ n) : Single (n + 1) i ↔ Single n i := by
  have h : i < 2 ^ (n + 1) := by rw [pow_succ]; omega
  simp only [Single, h, hi, true_and, ones, left hi.le, left hi]

lemma single_right (n i : ℕ) : Single (n + 1) (2 ^ n + i) ↔ New n i := by
  unfold Single New
  rw [Nat.add_assoc, right_ones, right_ones, pow_succ]
  omega

private lemma middle (hi : i ≤ 2 ^ n) :
    height (n + 2) (2 ^ (n + 1) + i) = Nat.fib (n + 2) := by
  rw [right_height, max_eq_left]
  unfold ones
  rw [left hi, ← (total n).2]
  exact (List.take_sublist i (stage n)).count_le 1

private lemma last (n i : ℕ) :
    height (n + 2) (3 * 2 ^ n + i) = Nat.fib (n + 2) + height n i := by
  rw [show 3 * 2 ^ n + i = 2 ^ (n + 1) + (2 ^ n + i) by rw [pow_succ]; omega,
    right_height, right_ones, show ones n (2 ^ n) = Nat.fib (n + 2) by
      rw [ones, whole, (total n).2], max_eq_right (Nat.le_add_right (Nat.fib (n + 2)) _)]

lemma new_middle (hi : i < 2 ^ n) : ¬New (n + 2) (2 ^ (n + 1) + i) := by
  unfold New
  rw [Nat.add_assoc, middle hi.le, middle hi]
  omega

lemma new_last (n i : ℕ) : New (n + 2) (3 * 2 ^ n + i) ↔ New n i := by
  unfold New
  rw [Nat.add_assoc, last, last, pow_succ, pow_succ]
  omega

private lemma one_level (i : ℕ) : New 1 i ↔ i = 0 := by
  by_cases h : i < 2
  · have e : stage 1 = [1, 1] := by
      have e' := ordinal_snoc [] 1
      simp at e'
      rw [stage, stage, e']
      rfl
    unfold New height part
    rw [e]
    interval_cases i <;> decide
  · have e : ¬ i < 2 ^ 1 := h
    exact iff_of_false (fun j => e j.1) (by omega)

/-- Read the binary address from the high end. A leading block is 0 or 11. -/
inductive Blocks : ℕ → ℕ → Prop
  | empty : Blocks 0 0
  | single {n i : ℕ} : Blocks n i → Blocks (n + 1) i
  | double {n i : ℕ} : Blocks n i → Blocks (n + 2) (3 * 2 ^ n + i)

lemma Blocks.new (h : Blocks n i) : New n i := by
  induction h with
  | empty => unfold New; decide
  | single _ ih => exact (new_left ih.1).mpr ih
  | double _ ih => exact (new_last _ _).mpr ih

theorem blocks (h : New n i) : Blocks n i := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    have hi := h.1
    match n with
    | 0 =>
      have : i = 0 := by norm_num at hi; omega
      subst i
      exact .empty
    | 1 =>
      rw [(one_level i).mp h]
      exact .single .empty
    | n + 2 =>
      by_cases low : i < 2 ^ (n + 1)
      · exact .single (ih _ (by omega) ((new_left low).mp h))
      have hp : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
      have hq : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := pow_succ' 2 (n + 1)
      by_cases mid : i < 3 * 2 ^ n
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ^ (n + 1) ≤ i by omega)
        exact (new_middle (n := n) (i := j) (by omega) h).elim
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 3 * 2 ^ n ≤ i by omega)
      exact .double (ih n (by omega) ((new_last _ _).mp h))

/-- Starting from seed q, append 0 or 11 on the right. At OEIS position x+1
these are the operations p ↦ 2p−1 and p ↦ 4p. -/
inductive Generated (q : ℕ) : ℕ → Prop
  | seed : Generated q q
  | single {x : ℕ} : Generated q x → Generated q (2 * x)
  | double {x : ℕ} : Generated q x → Generated q (4 * x + 3)

lemma Blocks.right_single (h : Blocks n i) : Blocks (n + 1) (2 * i) := by
  induction h with
  | empty => exact .single .empty
  | single _ ih => exact .single ih
  | @double n i _ ih =>
    rw [show 2 * (3 * 2 ^ n + i) = 3 * 2 ^ (n + 1) + 2 * i by rw [pow_succ]; omega]
    exact .double ih

lemma Blocks.right_double (h : Blocks n i) : Blocks (n + 2) (4 * i + 3) := by
  induction h with
  | empty => exact .double .empty
  | single _ ih => exact .single ih
  | @double n i _ ih =>
    rw [show 4 * (3 * 2 ^ n + i) + 3 = 3 * 2 ^ (n + 2) + (4 * i + 3) by
      rw [pow_succ, pow_succ]; omega]
    exact .double ih

variable {q r : ℕ}

lemma Blocks.generate (h : Blocks n i) (hr : Generated q r) : Generated q (r * 2 ^ n + i) := by
  induction h generalizing r with
  | empty => simpa
  | @single n i _ ih =>
    rw [pow_succ', ← mul_assoc, mul_comm r]
    exact ih (.single hr)
  | @double n i _ ih =>
    rw [show r * 2 ^ (n + 2) + (3 * 2 ^ n + i) = (4 * r + 3) * 2 ^ n + i by ring]
    exact ih (.double hr)

lemma Generated.decompose (h : Generated q x) :
    ∃ n i, Blocks n i ∧ x = q * 2 ^ n + i := by
  induction h with
  | seed => exact ⟨0, 0, .empty, by simp⟩
  | single _ ih =>
    obtain ⟨n, i, hi, rfl⟩ := ih
    exact ⟨_, _, hi.right_single, by ring⟩
  | double _ ih =>
    obtain ⟨n, i, hi, rfl⟩ := ih
    exact ⟨_, _, hi.right_double, by ring⟩

theorem first_addresses (i : ℕ) : (∃ n, New n i) ↔ Generated 0 i := by
  constructor
  · rintro ⟨n, hn⟩
    simpa using (blocks hn).generate (Generated.seed (q := 0))
  · intro h
    obtain ⟨n, j, hj, e⟩ := h.decompose
    simp at e
    exact ⟨n, e.symm ▸ hj.new⟩

theorem one_addresses (i : ℕ) : (∃ n, Single n i) ↔ i = 0 ∨ Generated 1 i := by
  constructor
  · rintro ⟨n, h⟩
    induction n with
    | zero => exact Or.inl (by have := h.1; norm_num at this; omega)
    | succ n ih =>
      by_cases hi : i < 2 ^ n
      · exact ih ((single_left hi).mp h)
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ^ n ≤ i by omega)
      have p := blocks ((single_right n j).mp h)
      exact Or.inr (by simpa using p.generate (Generated.seed (q := 1)))
  · rintro (rfl | h)
    · exact ⟨0, by unfold Single; decide⟩
    obtain ⟨n, j, hj, e⟩ := h.decompose
    rw [one_mul] at e
    rw [e]
    exact ⟨n + 1, (single_right n j).mpr hj.new⟩

/-! ## From finite prefixes to the infinite sequence -/

def history (i : ℕ) := part i i

private lemma larger (h : i ≤ 2 ^ n) (e : n ≤ k) : part k i = part n i := by
  induction k, e using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [left (h.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hk)), ih]

theorem history_eq (h : i ≤ 2 ^ n) : history i = part n i := by
  have hi : i ≤ 2 ^ i := (Nat.lt_pow_self (by decide : 1 < 2)).le
  exact (larger hi (le_max_left i n)).symm.trans (larger h (le_max_right i n))

/-- Entry at zero-based address i, i.e. a(i+1) in the source. -/
def entry (i : ℕ) := (stage i)[i]'(by rw [size]; exact Nat.lt_pow_self (by decide))

theorem history_succ (i : ℕ) : history (i + 1) = history i ++ [entry i] := by
  have hi : i < 2 ^ i := Nat.lt_pow_self (by decide)
  rw [history_eq hi, history_eq hi.le]
  exact List.take_succ_eq_append_getElem (by simpa)

def Fresh (i : ℕ) := entry i ∉ history i

lemma fresh_iff (h : i < 2 ^ n) : Fresh i ↔ New n i := by
  unfold New height
  rw [← history_eq h, ← history_eq h.le, history_succ, List.toFinset_append,
    show [entry i].toFinset = {entry i} by simp, union_comm, singleton_union]
  by_cases he : entry i ∈ (history i).toFinset
  · rw [insert_eq_of_mem he]
    simp [Fresh, List.mem_toFinset.mp he]
  · rw [card_insert_of_notMem he]
    simp [Fresh, h, show entry i ∉ history i by simpa using he]

lemma one_iff (h : i < 2 ^ n) : entry i = 1 ↔ Single n i := by
  unfold Single ones
  rw [← history_eq h, ← history_eq h.le, history_succ, List.count_append]
  by_cases e : entry i = 1 <;> simp [e, h]

theorem fresh_positions (i : ℕ) : Fresh i ↔ Generated 0 i := by
  rw [← first_addresses]
  exact ⟨fun h => ⟨i, (fresh_iff (Nat.lt_pow_self (by decide))).mp h⟩,
    fun ⟨_, h⟩ => (fresh_iff h.1).mpr h⟩

theorem ones_positions (i : ℕ) : entry i = 1 ↔ i = 0 ∨ Generated 1 i := by
  rw [← one_addresses]
  exact ⟨fun h => ⟨i, (one_iff (Nat.lt_pow_self (by decide))).mp h⟩,
    fun ⟨_, h⟩ => (one_iff h.1).mpr h⟩

lemma level_interval (i : ℕ) :
    (history i).toFinset = Icc 1 (history i).toFinset.card := interval i i

lemma fresh_value (h : Fresh i) : entry i = (history (i + 1)).toFinset.card := by
  have hm : entry i ∈ (history (i + 1)).toFinset := by simp [history_succ]
  rw [level_interval, mem_Icc] at hm
  have nh : entry i ∉ (history i).toFinset := by simpa [Fresh] using h
  have e : (history (i + 1)).toFinset.card = (history i).toFinset.card + 1 := by
    rw [history_succ, List.toFinset_append, union_comm]
    simpa using card_insert_of_notMem nh
  rw [level_interval, mem_Icc] at nh
  omega

open scoped Classical

/-- A048297 uses offset zero. Here i is the position minus one. -/
def AtIndex (j i : ℕ) : Prop :=
  Generated 0 i ∧ ((range i).filter (Generated 0)).card = j

private lemma index_card (i : ℕ) :
    ((range i).filter (Generated 0)).card = (history i).toFinset.card := by
  induction i with
  | zero => simp [history, part]
  | succ i ih =>
    rw [range_add_one, filter_insert, history_succ, List.toFinset_append, union_comm,
      show [entry i].toFinset = {entry i} by simp, singleton_union]
    by_cases e : Generated 0 i
    · have nh : entry i ∉ (history i).toFinset := by
        rw [List.mem_toFinset]
        exact (fresh_positions i).mpr e
      rw [if_pos e, card_insert_of_notMem (by simp), card_insert_of_notMem nh, ih]
    · have h : entry i ∈ (history i).toFinset := by
        simpa [← fresh_positions, Fresh] using e
      rw [if_neg e, insert_eq_of_mem h, ih]

theorem first_occurrence (j i : ℕ) : AtIndex j i ↔ Fresh i ∧ entry i = j + 1 := by
  rw [AtIndex, index_card, ← fresh_positions]
  by_cases h : Fresh i
  · have e : entry i ∉ (history i).toFinset := by simpa [Fresh] using h
    rw [fresh_value h, history_succ, List.toFinset_append, union_comm,
      show [entry i].toFinset = {entry i} by simp, singleton_union, card_insert_of_notMem e]
    simp
  · simp [h]

private lemma fib_bound (n : ℕ) : n + 1 ≤ Nat.fib (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h : 0 < Nat.fib (n + 1) := Nat.fib_pos.mpr (Nat.succ_pos n)
    rw [Nat.fib_add_two]
    change n + 1 + 1 ≤ Nat.fib (n + 1) + Nat.fib (n + 2)
    omega

theorem exists_index (j : ℕ) : ∃ i, AtIndex j i := by
  have h : j + 1 ∈ history (2 ^ (j + 1)) := by
    rw [history_eq (le_refl (2 ^ (j + 1))), whole, ← List.mem_toFinset,
      (total _).1, mem_Icc]
    exact ⟨by omega, fib_bound j⟩
  have e : ∃ i, j + 1 ∈ history i := ⟨_, h⟩
  have p := Nat.find_spec e
  generalize l : Nat.find e = t at p
  cases t with
  | zero => simp [history, part] at p
  | succ i =>
    have notMem := Nat.find_min e (m := i) (by omega)
    rw [history_succ, List.mem_append, List.mem_singleton] at p
    have eq := (p.resolve_left notMem).symm
    exact ⟨i, (first_occurrence _ _).mpr ⟨by rw [Fresh, eq]; exact notMem, eq⟩⟩

/-! ## The two Fibonacci boundary values -/

private lemma ends (k : ℕ) :
    New (2 * k) (2 ^ (2 * k) - 1) ∧
    New (2 * k + 1) (2 ^ (2 * k + 1) - 2) ∧
    ¬New (2 * k + 1) (2 ^ (2 * k + 1) - 1) := by
  induction k with
  | zero =>
    have h : New 0 0 := by unfold New; decide
    exact ⟨h, (one_level 0).mpr rfl, fun e => absurd ((one_level _).mp e) (by decide)⟩
  | succ k ih =>
    have p : 0 < 2 ^ (2 * k) := Nat.two_pow_pos _
    have q : 2 ≤ 2 ^ (2 * k + 1) := by rw [pow_succ]; omega
    have shift (n c : ℕ) (h : c ≤ 2 ^ n) :
        New (n + 2) (2 ^ (n + 2) - c) ↔ New n (2 ^ n - c) := by
      rw [show 2 ^ (n + 2) - c = 3 * 2 ^ n + (2 ^ n - c) by
        rw [pow_succ, pow_succ]; omega, new_last]
    rw [show 2 * (k + 1) = 2 * k + 2 by omega,
      show 2 * k + 2 + 1 = 2 * k + 1 + 2 by omega,
      shift _ 1 p, shift _ 2 q, shift _ 1 (by omega)]
    exact ih

private lemma total_height (n : ℕ) :
    (history (2 ^ n)).toFinset.card = Nat.fib (n + 1) := by
  rw [history_eq (le_refl (2 ^ n)), whole, (total n).1, Nat.card_Icc]
  omega

theorem fourth_power (k : ℕ) : entry (4 ^ k - 1) = Nat.fib (2 * k + 1) := by
  have p : 0 < 2 ^ (2 * k) := Nat.two_pow_pos _
  have h := (ends k).1
  rw [show 4 ^ k = 2 ^ (2 * k) by rw [pow_mul]; rfl,
    fresh_value ((fresh_iff h.1).mpr h), Nat.sub_add_cancel p, total_height]

theorem twice_fourth (k : ℕ) : entry (2 * 4 ^ k - 2) = Nat.fib (2 * k + 2) := by
  let n := 2 * k + 1
  have p : 2 ≤ 2 ^ n := by
    unfold n
    rw [pow_succ]
    have := Nat.two_pow_pos (2 * k)
    omega
  have h : New n (2 ^ n - 2) := (ends k).2.1
  have last_seen : ¬Fresh (2 ^ n - 1) := by
    rw [fresh_iff (n := n) (by omega)]
    exact (ends k).2.2
  have mem : entry (2 ^ n - 1) ∈ (history (2 ^ n - 1)).toFinset := by
    simpa [Fresh] using last_seen
  have e : (history (2 ^ n)).toFinset = (history (2 ^ n - 1)).toFinset := by
    have h' := history_succ (2 ^ n - 1)
    rw [Nat.sub_add_cancel (by omega)] at h'
    rw [h', List.toFinset_append, union_comm]
    simpa using insert_eq_of_mem mem
  rw [show 2 * 4 ^ k = 2 ^ n by unfold n; rw [pow_succ', pow_mul]; rfl,
    fresh_value ((fresh_iff h.1).mpr h), show 2 ^ n - 2 + 1 = 2 ^ n - 1 by omega, ← e]
  exact total_height n

/-- The printed n+1 shift already fails at n = 1. Address six is position seven. -/
theorem index_correction : AtIndex 2 6 ∧ entry 6 = 3 := by
  have h : entry 6 = 3 := twice_fourth 1
  have e : New 3 6 := (ends 1).2.1
  exact ⟨(first_occurrence 2 6).mpr ⟨(fresh_iff e.1).mpr e, h⟩, h⟩

end OrdinalRows
