import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Ranking decimal words with palindromic successive differences

Amarnath Murthy's question on OEIS A086918. The recurrences for `bridge`
and `tailCount` remove two digits or one digit at a time. `rank_correct`
identifies the resulting sum with a count of actual natural numbers.
-/

namespace DifferenceRank

open Finset

/-- Absolute differences along the path starting at digit `a`. -/
def gaps (a : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: w => a.dist x :: gaps x w

abbrev Pal (s : List ℕ) := s.reverse = s

/-- Drop only the *initial* zero differences. -/
abbrev Good (s : List ℕ) := Pal (s.dropWhile (· == 0))

abbrev Valid (w : List ℕ) :=
  3 ≤ w.length ∧ w.headD 0 ≠ 0 ∧ Good (gaps (w.headD 0) w.tail)

def decimal (k : ℕ) : List ℕ := (Nat.digits 10 k).reverse

abbrev Member (k : ℕ) := Valid (decimal k)

def value (w : List ℕ) : ℕ := Nat.ofDigits 10 w.reverse

theorem value_cons (x : ℕ) (w : List ℕ) :
    value (x :: w) = value w + 10 ^ w.length * x :=
  Nat.ofDigits_reverse_cons w x

theorem value_snoc (w : List ℕ) (y : ℕ) :
    value (w ++ [y]) = y + 10 * value w := by
  simp only [value, List.reverse_append, List.reverse_singleton, List.singleton_append,
    Nat.ofDigits_cons]

theorem gaps_snoc (a : ℕ) (w : List ℕ) (y b : ℕ) :
    gaps a (w ++ [y, b]) = gaps a (w ++ [y]) ++ [y.dist b] := by
  induction w generalizing a with
  | nil => rfl
  | cons x w ih => simp only [List.cons_append, gaps, ih]

theorem pal_ends (u v : ℕ) (s : List ℕ) :
    Pal (u :: (s ++ [v])) ↔ u = v ∧ Pal s := by
  simp [Pal, eq_comm]
  exact fun h _ => h

/-- Fixed-width words. Internal zeros, including initial ones, are allowed. -/
def words : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | n + 1 => (range 10).biUnion fun x => (words n).image (List.cons x)

theorem mem_words (n : ℕ) (w : List ℕ) :
    w ∈ words n ↔ w.length = n ∧ ∀ d ∈ w, d < 10 := by
  induction n generalizing w with
  | zero => simp [words]; aesop
  | succ n ih =>
    cases w <;> simp [words, ih, and_assoc, and_left_comm, and_comm]

theorem sum_cons (n : ℕ) (f : List ℕ → ℕ) :
    ∑ w ∈ words (n + 1), f w = ∑ x ∈ range 10, ∑ w ∈ words n, f (x :: w) := by
  rw [words, sum_biUnion]
  · exact sum_congr rfl fun x _ => sum_image fun _ _ _ _ h => (List.cons.inj h).2
  · intro x _ y _ h
    exact disjoint_left.mpr fun w h₁ h₂ => by
      obtain ⟨u, _, rfl⟩ := mem_image.mp h₁
      obtain ⟨v, _, e⟩ := mem_image.mp h₂
      exact h (List.cons.inj e).1.symm

theorem sum_snoc (n : ℕ) (f : List ℕ → ℕ) :
    ∑ w ∈ words (n + 1), f w = ∑ y ∈ range 10, ∑ w ∈ words n, f (w ++ [y]) := by
  induction n generalizing f with
  | zero => rw [sum_cons]; simp [words]
  | succ n ih =>
    rw [sum_cons]
    conv_lhs => enter [2, x]; rw [ih]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => (sum_cons n (fun w => f (w ++ [y]))).symm

/-- With exterior digits a,b, count n-digit fillings up to k. In start
mode, the first difference has to be nonzero. -/
def bridge (start : Bool) (n a b k : ℕ) : ℕ :=
  ∑ w ∈ words n,
    if (start = true → (w ++ [b]).headD a ≠ a) ∧
        Pal (gaps a (w ++ [b])) ∧ value w ≤ k then 1 else 0

theorem bridge_zero (s : Bool) (a b k : ℕ) :
    bridge s 0 a b k = if s = true → b ≠ a then 1 else 0 := by
  simp [bridge, words, gaps, Pal, value]

theorem bridge_one (s : Bool) (a b k : ℕ) :
    bridge s 1 a b k =
      ∑ x ∈ range 10, if (s = true → x ≠ a) ∧ a.dist x = x.dist b ∧ x ≤ k then 1 else 0 := by
  unfold bridge
  rw [sum_cons]
  simp only [words, sum_singleton, List.cons_append, List.nil_append, List.headD_cons,
    gaps, value, List.reverse_singleton, Nat.ofDigits_singleton]
  simp [Pal, eq_comm]

private lemma gate (p : Prop) [Decidable p] (n : ℕ) (f : List ℕ → ℕ) :
    (if p then ∑ w ∈ words n, f w else 0) = ∑ w ∈ words n, if p then f w else 0 := by
  simp only [sum_ite_irrel, sum_const_zero]

theorem bridge_step (s : Bool) (n a b k : ℕ) :
    bridge s (n + 2) a b k =
      ∑ x ∈ range 10, ∑ y ∈ range 10,
        if (s = true → x ≠ a) ∧ a.dist x = y.dist b ∧ 10 ^ (n + 1) * x + y ≤ k then
          bridge false n x y ((k - (10 ^ (n + 1) * x + y)) / 10)
        else 0 := by
  unfold bridge
  rw [sum_cons]
  apply sum_congr rfl
  intro x _
  rw [sum_snoc]
  apply sum_congr rfl
  intro y _
  rw [gate]
  apply sum_congr rfl
  intro w hw
  have e := ((mem_words n w).mp hw).1
  simp only [List.cons_append, List.headD_cons, List.append_assoc, List.nil_append,
    gaps, gaps_snoc, pal_ends, value_cons, value_snoc, List.length_append,
    List.length_singleton, e, Bool.false_eq_true, false_implies, true_and]
  rw [← ite_and]
  congr 1
  apply propext
  constructor
  · rintro ⟨h, ⟨e₁, h₁⟩, hk⟩
    exact ⟨⟨h, e₁, by omega⟩, h₁, by omega⟩
  · rintro ⟨⟨h, e₁, hle⟩, h₁, hk⟩
    exact ⟨h, ⟨e₁, h₁⟩, by omega⟩

/-- Remaining digits when only the leading digit has been fixed. -/
def tailCount (n a k : ℕ) : ℕ :=
  ∑ w ∈ words n, if Good (gaps a w) ∧ value w ≤ k then 1 else 0

theorem tail_zero (a k : ℕ) : tailCount 0 a k = 1 := by
  simp [tailCount, words, value, gaps, Good, Pal]

private lemma first_step (a k : ℕ) (w : List ℕ) :
    (if Good (gaps a w) ∧ value w ≤ k then 1 else 0 : ℕ) =
      (if w.headD a = a ∧ Good (gaps a w) ∧ value w ≤ k then 1 else 0) +
      (if w.headD a ≠ a ∧ Pal (gaps a w) ∧ value w ≤ k then 1 else 0) := by
  cases w with
  | nil => simp
  | cons x w =>
    by_cases h : x = a
    · simp [h]
    have hd : a.dist x ≠ 0 := by unfold Nat.dist; omega
    simp [h, Good, gaps, hd]

theorem tail_step (n a k : ℕ) (ha : a < 10) :
    tailCount (n + 1) a k =
      (if 10 ^ n * a ≤ k then tailCount n a (k - 10 ^ n * a) else 0) +
      ∑ b ∈ range 10, if b ≤ k then bridge true n a b ((k - b) / 10) else 0 := by
  unfold tailCount bridge
  simp_rw [first_step a k, sum_add_distrib]
  congr 1
  · rw [sum_cons, sum_eq_single_of_mem a (mem_range.mpr ha), gate]
    · apply sum_congr rfl
      intro w hw
      have e := ((mem_words n w).mp hw).1
      simp only [List.headD_cons, true_and, gaps, Nat.dist_self, Good, List.dropWhile_cons,
        beq_self_eq_true, if_true, value_cons, e, ← ite_and]
      congr 1
      apply propext
      constructor
      · rintro ⟨h, hk⟩
        exact ⟨by omega, h, by omega⟩
      · rintro ⟨hle, h, hk⟩
        exact ⟨h, by omega⟩
    · intro x _ hx
      simp [hx]
  · rw [sum_snoc]
    apply sum_congr rfl
    intro b _
    rw [gate]
    apply sum_congr rfl
    intro w _
    simp only [true_implies, value_snoc, ← ite_and]
    congr 1
    apply propext
    constructor
    · rintro ⟨h, h', hk⟩
      exact ⟨by omega, h, h', by omega⟩
    · rintro ⟨hle, h, h', hk⟩
      exact ⟨h, h', by omega⟩

/-- Width-by-width count. The length threshold is part of the question. -/
def layer (j k : ℕ) : ℕ :=
  match j with
  | 0 => 0
  | n + 1 => ∑ a ∈ range 10,
    if 2 ≤ n ∧ a ≠ 0 ∧ 10 ^ n * a ≤ k then tailCount n a (k - 10 ^ n * a) else 0

theorem layer_count (j k : ℕ) :
    layer j k = ∑ w ∈ words j, if Valid w ∧ value w ≤ k then 1 else 0 := by
  cases j with
  | zero => simp [layer, words, Valid]
  | succ n =>
    rw [layer, sum_cons]
    apply sum_congr rfl
    intro a _
    unfold tailCount
    rw [gate]
    apply sum_congr rfl
    intro w hw
    have e := ((mem_words n w).mp hw).1
    simp only [← ite_and, Valid, List.length_cons, List.headD_cons, List.tail_cons, value_cons, e]
    congr 1
    apply propext
    constructor
    · rintro ⟨⟨h, ha, hle⟩, h', hk⟩
      exact ⟨⟨by omega, ha, h'⟩, by omega⟩
    · rintro ⟨⟨h, ha, h'⟩, hk⟩
      exact ⟨⟨by omega, ha, by omega⟩, h', by omega⟩

theorem canonical {n : ℕ} {w : List ℕ} (hw : w ∈ words n) (h : Valid w) :
    decimal (value w) = w := by
  unfold decimal value
  rw [Nat.digits_ofDigits 10 (by decide), List.reverse_reverse]
  · intro x hx
    exact ((mem_words n w).mp hw).2 x (List.mem_reverse.mp hx)
  · intro he
    cases w with
    | nil => simp at he
    | cons a w => simpa using h.2.1

theorem decimal_mem (i : ℕ) : decimal i ∈ words (decimal i).length := by
  apply (mem_words _ _).mpr
  exact ⟨rfl, fun _ h => Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp h)⟩

private lemma by_number {n : ℕ} {w : List ℕ} (hw : w ∈ words n) (k : ℕ) :
    (if Valid w ∧ value w ≤ k then 1 else 0 : ℕ) =
      ∑ i ∈ range (k + 1), if decimal i = w then (if Member i then 1 else 0) else 0 := by
  have e (i : ℕ) : decimal i = w ∧ Member i ↔ i = value w ∧ Valid w := by
    constructor
    · rintro ⟨rfl, hi⟩
      exact ⟨by simp [value, decimal, Nat.ofDigits_digits], hi⟩
    · rintro ⟨rfl, hi⟩
      exact ⟨canonical hw hi, by unfold Member; rwa [canonical hw hi]⟩
  simp_rw [← ite_and, e, ite_and, sum_ite_eq', mem_range, Nat.lt_succ_iff]
  split_ifs <;> tauto

/-- The inclusive counting function, hence the one-based index at a member. -/
def rank (k : ℕ) : ℕ :=
  ∑ j ∈ range ((decimal k).length + 1), layer j k

theorem rank_correct (k : ℕ) :
    rank k = #{i ∈ range (k + 1) | Member i} := by
  unfold rank
  simp_rw [layer_count]
  have h (j : ℕ) : (∑ w ∈ words j, if Valid w ∧ value w ≤ k then 1 else 0 : ℕ) =
      ∑ i ∈ range (k + 1), if (decimal i).length = j then (if Member i then 1 else 0) else 0 := by
    calc
      _ = ∑ w ∈ words j, ∑ i ∈ range (k + 1),
            if decimal i = w then (if Member i then 1 else 0) else 0 :=
        sum_congr rfl fun _ hw => by_number hw k
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        have hi := ((mem_words _ _).mp (decimal_mem i)).2
        simp only [sum_ite_eq, mem_words, and_iff_left hi]
  simp_rw [h]
  rw [sum_comm, card_filter]
  apply sum_congr rfl
  intro i hi
  have le : (decimal i).length ≤ (decimal k).length := by
    simpa [decimal] using Nat.le_length_digits_le 10 i k (Nat.le_of_lt_succ (mem_range.mp hi))
  simp [sum_ite_eq, le]

end DifferenceRank
