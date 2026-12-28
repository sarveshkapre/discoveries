import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Words increasing at distances two and three

A141043, posed by Shravas Rao. We prove Paul Barry's binomial formula,
allowing the alphabet size to vary independently of the word length.
Lists store words in reverse order, so the last letter is at the head.
-/

namespace SpacedWords

open Finset

/-- Every available predecessor two or three places back is smaller. -/
def Good : List ℕ → Prop
  | [] => True
  | x :: w => Good w ∧ ∀ z ∈ w.tail.take 2, z < x

/-- The same conclusion holds at every distance at least two. -/
theorem earlier {x : ℕ} {w : List ℕ} (h : Good (x :: w)) :
    ∀ z ∈ w.tail, z < x := by
  cases w with
  | nil => simp
  | cons y w =>
    cases w with
    | nil => simp
    | cons a t =>
      have ha : a < x := h.2 a (by simp)
      have ht := earlier (x := a) (w := t) h.1.1
      intro z hz
      simp only [List.tail_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact ha
      cases t with
      | nil => simp at hz
      | cons b t =>
        rcases List.mem_cons.mp hz with rfl | hz
        · exact h.2 z (by simp)
        · exact lt_trans (ht z hz) ha
termination_by w.length

theorem good_cons (x : ℕ) (w : List ℕ) :
    Good (x :: w) ↔ Good w ∧ ∀ z ∈ w.tail, z < x :=
  ⟨fun h => ⟨h.1, earlier h⟩, fun h => ⟨h.1, fun z hz => h.2 z (List.mem_of_mem_take hz)⟩⟩

/-- All letters lie between 1 and m, inclusively. -/
def Valid (m : ℕ) (w : List ℕ) : Prop := Good w ∧ ∀ z ∈ w, 0 < z ∧ z ≤ m

theorem split_last (m x y : ℕ) (w : List ℕ) :
    Valid m (x :: y :: w) ↔
      (0 < x ∧ x ≤ m ∧ Valid (x - 1) (y :: w)) ∨
      (0 < x ∧ x ≤ y ∧ y ≤ m ∧ Valid (x - 1) w) := by
  simp only [Valid, good_cons, List.tail_cons, List.forall_mem_cons]
  constructor
  · rintro ⟨⟨⟨hw, hy⟩, hx⟩, hxm, hym, hm⟩
    by_cases h : y < x
    · exact .inl ⟨by omega, by omega, ⟨hw, hy⟩, by omega, fun z hz => by
        have := hm z hz
        have := hx z hz
        omega⟩
    · exact .inr ⟨by omega, by omega, by omega, hw, fun z hz => by
        have := hm z hz
        have := hx z hz
        omega⟩
  · rintro (⟨hx, hxm, ⟨hw, hy⟩, hyx, ht⟩ | ⟨hx, hxy, hym, hw, ht⟩)
    · exact ⟨⟨⟨hw, hy⟩, fun z hz => by have := ht z hz; omega⟩,
        by omega, by omega, fun z hz => by have := ht z hz; omega⟩
    · refine ⟨⟨⟨hw, ?_⟩, fun z hz => by have := ht z hz; omega⟩,
        by omega, by omega, fun z hz => by have := ht z hz; omega⟩
      intro z hz
      have := ht z (List.mem_of_mem_tail hz)
      omega

/-- Append a strict new maximum, with the preceding alphabet restricted accordingly. -/
def single (m : ℕ) (f : ℕ → Finset (List ℕ)) : Finset (List ℕ) :=
  (range m).biUnion fun i => (f i).image (List.cons (i + 1))

/-- A final weak descent, sorted by its larger letter and then its smaller one. -/
def double (m : ℕ) (f : ℕ → Finset (List ℕ)) : Finset (List ℕ) :=
  (range m).biUnion fun j =>
    (range (j + 1)).biUnion fun i => (f i).image fun w => (i + 1) :: (j + 1) :: w

@[simp] theorem mem_single (x m : ℕ) (w : List ℕ) (f : ℕ → Finset (List ℕ)) :
    x :: w ∈ single m f ↔ 0 < x ∧ x ≤ m ∧ w ∈ f (x - 1) := by
  simp only [single, mem_biUnion, mem_range, mem_image, List.cons.injEq]
  constructor
  · rintro ⟨i, h, _, hw, rfl, rfl⟩
    exact ⟨by omega, by omega, hw⟩
  · rintro ⟨hx, hm, hw⟩
    exact ⟨x - 1, by omega, w, hw, by omega, rfl⟩

@[simp] theorem mem_double (x y m : ℕ) (w : List ℕ) (f : ℕ → Finset (List ℕ)) :
    x :: y :: w ∈ double m f ↔ 0 < x ∧ x ≤ y ∧ y ≤ m ∧ w ∈ f (x - 1) := by
  simp only [double, mem_biUnion, mem_range, mem_image, List.cons.injEq]
  constructor
  · rintro ⟨j, hj, i, hi, _, hw, rfl, rfl, rfl⟩
    exact ⟨by omega, by omega, by omega, hw⟩
  · rintro ⟨hx, hy, hm, hw⟩
    exact ⟨y - 1, by omega, x - 1, by omega, w, hw, by omega, by omega, rfl⟩

def words : ℕ → ℕ → Finset (List ℕ)
  | 0, _ => {[]}
  | 1, m => single m (fun _ => {[]})
  | n + 2, m => single m (words (n + 1)) ∪ double m (words n)

/-- Exact correspondence with the local inequalities, including the first three letters. -/
theorem mem_words (n m : ℕ) (w : List ℕ) :
    w ∈ words n m ↔ w.length = n ∧ Valid m w := by
  match n, w with
  | 0, [] => simp [words, Valid, Good]
  | 0, _ :: _ => simp [words]
  | 1, [] => simp [words, single]
  | 1, [x] => simp [words, Valid, Good]
  | 1, x :: y :: w => simp [words]
  | n + 2, [] => simp [words, single, double]
  | n + 2, [x] =>
    rw [words, mem_union, mem_single, mem_words (n + 1)]
    simp [double]
  | n + 2, x :: y :: w =>
    rw [words, mem_union, mem_single, mem_double, mem_words (n + 1), mem_words n, split_last]
    simp only [List.length_cons, Nat.add_right_cancel_iff]
    tauto
termination_by n

theorem card_single (m : ℕ) (f : ℕ → Finset (List ℕ)) :
    (single m f).card = ∑ i ∈ range m, (f i).card := by
  unfold single
  rw [card_biUnion]
  · exact sum_congr rfl fun i _ => card_image_of_injective _ (by
      intro a b h
      exact (List.cons.inj h).2)
  · intro i _ j _ h
    apply disjoint_left.mpr
    simp only [mem_image]
    rintro _ ⟨u, _, rfl⟩ ⟨v, _, he⟩
    exact h (Nat.succ.inj (List.cons.inj he).1.symm)

theorem card_double (m : ℕ) (f : ℕ → Finset (List ℕ)) :
    (double m f).card = ∑ j ∈ range m, ∑ i ∈ range (j + 1), (f i).card := by
  unfold double
  rw [card_biUnion]
  · refine sum_congr rfl fun j _ => ?_
    rw [card_biUnion]
    · exact sum_congr rfl fun i _ => card_image_of_injective _ (by
        intro a b h
        exact (List.cons.inj (List.cons.inj h).2).2)
    · intro i _ k _ h
      apply disjoint_left.mpr
      simp only [mem_image]
      rintro _ ⟨u, _, rfl⟩ ⟨v, _, he⟩
      exact h (Nat.succ.inj (List.cons.inj he).1.symm)
  · intro i _ k _ h
    apply disjoint_left.mpr
    simp only [mem_biUnion, mem_image]
    rintro _ ⟨_, _, u, _, rfl⟩ ⟨_, _, v, _, he⟩
    exact h (Nat.succ.inj (List.cons.inj (List.cons.inj he).2).1.symm)

theorem recurrence (n m : ℕ) :
    (words (n + 2) m).card = (∑ j ∈ range m, (words (n + 1) j).card) +
      ∑ j ∈ range m, ∑ i ∈ range (j + 1), (words n i).card := by
  rw [words, card_union_of_disjoint, card_single, card_double]
  apply disjoint_left.mpr
  intro w hs hd
  obtain ⟨j, _, ht⟩ := mem_biUnion.mp hd
  obtain ⟨i, hi, hh⟩ := mem_biUnion.mp ht
  obtain ⟨t, _, rfl⟩ := mem_image.mp hh
  have h := ((mem_words ..).mp ((mem_single ..).mp hs).2.2).2.2 (j + 1) (by simp)
  have := mem_range.mp hi
  omega

/-- With r pairs there are n-r blocks. Each pair removes one strict separator. -/
def term (n m r : ℕ) : ℕ := (n - r).choose r * (m + r).choose n

private theorem hockey (m d n : ℕ) (h : d ≤ n) :
    ∑ i ∈ range m, (i + d).choose n = (m + d).choose (n + 1) := by
  induction m with
  | zero => simp [Nat.choose_eq_zero_of_lt (show d < n + 1 by omega)]
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.succ_add, Nat.choose_succ_succ, Nat.add_comm]

private theorem single_term (n m r : ℕ) :
    ∑ j ∈ range m, term n j r = (n - r).choose r * (m + r).choose (n + 1) := by
  unfold term
  rw [← mul_sum]
  by_cases h : r ≤ n
  · rw [hockey _ _ _ h]
  · simp [Nat.choose_eq_zero_of_lt (show n - r < r by omega)]

private theorem double_term (n m r : ℕ) (h : r ≤ n) :
    ∑ j ∈ range m, ∑ i ∈ range (j + 1), term n i r =
      (n - r).choose r * (m + (r + 1)).choose (n + 2) := by
  simp_rw [single_term, show ∀ j : ℕ, j + 1 + r = j + (r + 1) from fun j => by omega]
  rw [← mul_sum, hockey _ _ _ (by omega)]

private theorem combine (n m r : ℕ) (h : r ≤ n) :
    (∑ j ∈ range m, term (n + 1) j (r + 1)) +
      (∑ j ∈ range m, ∑ i ∈ range (j + 1), term n i r) = term (n + 2) m (r + 1) := by
  rw [single_term, double_term _ _ _ h, term,
    show n + 2 - (r + 1) = n - r + 1 by omega, Nat.choose_succ_succ,
    show n + 1 - (r + 1) = n - r by omega, add_mul, Nat.add_comm]

private theorem sum_rec (n m : ℕ) :
    (∑ j ∈ range m, ∑ r ∈ range (n + 2), term (n + 1) j r) +
      (∑ j ∈ range m, ∑ i ∈ range (j + 1), ∑ r ∈ range (n + 1), term n i r) =
      ∑ r ∈ range (n + 3), term (n + 2) m r := by
  have hw (j : ℕ) :
      ∑ i ∈ range (j + 1), ∑ r ∈ range (n + 1), term n i r =
      ∑ r ∈ range (n + 1), ∑ i ∈ range (j + 1), term n i r := sum_comm
  simp_rw [hw]
  rw [sum_comm, sum_comm (s := range m), sum_range_succ',
    sum_range_succ (n := n + 2), sum_range_succ' (n := n + 1) (f := term (n + 2) m)]
  have ht : term (n + 2) m (n + 2) = 0 := by
    simp [term, Nat.choose_eq_zero_of_lt]
  rw [ht, add_zero, add_right_comm, ← sum_add_distrib, single_term]
  congr 1
  · exact sum_congr rfl fun r hr => combine _ _ _ (Nat.le_of_lt_succ (mem_range.mp hr))

/-- Count all words, with length and alphabet size independent. -/
theorem count (n m : ℕ) :
    (words n m).card = ∑ r ∈ range (n + 1), term n m r := by
  match n with
  | 0 => simp [words, term]
  | 1 => simp [words, card_single, sum_range_succ, term]
  | n + 2 =>
    rw [recurrence, ← sum_rec]
    simp_rw [count (n + 1), count n]
termination_by n

/-- Barry's formula, with k the total number of blocks. -/
theorem full (n : ℕ) :
    (words n n).card =
      ∑ k ∈ range (n + 1), k.choose (n - k) * (2 * n - k).choose n := by
  rw [count, ← sum_range_reflect (term n n)]
  refine sum_congr rfl fun k hk => ?_
  have := mem_range.mp hk
  simp only [term, Nat.add_sub_cancel]
  rw [show n - (n - k) = k by omega, show n + (n - k) = 2 * n - k by omega]

end SpacedWords
