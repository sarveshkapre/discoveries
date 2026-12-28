import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Find
import Mathlib.Data.List.Count

/-!
# Greedy sums of products of distinct primorials (OEIS A328483)

A multiplicative covering argument bounds the greedy quotients. The
sequence of place values need never be sorted or computed explicitly.
-/

namespace GreedyPrimorial

open Finset

/-- Index zero gives the first nontrivial primorial, 2. -/
noncomputable def place (i : ℕ) : ℕ := ∏ j ∈ range (i + 1), Nat.nth Nat.Prime j

/-- A129912, with the empty product giving 1. -/
def Coin (c : ℕ) : Prop := ∃ s : Finset ℕ, c = ∏ i ∈ s, place i

private lemma place_zero : place 0 = 2 := by simp [place]

private lemma place_step (i : ℕ) :
    place (i + 1) = place i * Nat.nth Nat.Prime (i + 1) := by
  exact prod_range_succ _ _

private lemma place_ge (i : ℕ) : 2 ≤ place i := by
  induction i with
  | zero => exact place_zero.ge
  | succ i ih =>
    rw [place_step]
    exact ih.trans (Nat.le_mul_of_pos_right _ (Nat.prime_nth_prime _).pos)

/-- Bertrand's theorem bounds the next prime by twice the previous one. -/
private lemma next_prime (i : ℕ) :
    Nat.nth Nat.Prime (i + 1) ≤ 2 * Nat.nth Nat.Prime i := by
  obtain ⟨p, hp, h₁, h₂⟩ := Nat.exists_prime_lt_and_le_two_mul _
    (Nat.prime_nth_prime i).ne_zero
  have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hi : i < Nat.count Nat.Prime p := hmono.lt_iff_lt.mp (by rwa [Nat.nth_count hp])
  calc
    _ ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime p) := hmono.monotone hi
    _ = p := Nat.nth_count hp
    _ ≤ _ := h₂

private noncomputable def total (k : ℕ) := ∏ i ∈ range k, place i

private lemma total_step (k : ℕ) : total (k + 1) = total k * place k := prod_range_succ _ _

private lemma total_gt (k : ℕ) : k < total k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    rw [total_step]
    have := Nat.mul_le_mul_left (total k) (place_ge k)
    omega

private lemma envelope (k : ℕ) : Nat.nth Nat.Prime (k + 1) ≤ 3 * total k := by
  induction k with
  | zero => simp [total]
  | succ k ih =>
    calc
      _ ≤ 2 * Nat.nth Nat.Prime (k + 1) := next_prime _
      _ ≤ place k * (3 * total k) := Nat.mul_le_mul (place_ge k) ih
      _ = 3 * total (k + 1) := by rw [total_step]; ac_rfl

private lemma overlap (k : ℕ) : place k ≤ 3 * total k := by
  cases k with
  | zero => simp [place_zero, total]
  | succ k =>
    rw [place_step, total_step]
    exact (Nat.mul_le_mul_left (place k) (envelope k)).trans_eq (by ac_rfl)

/-- If the old products do not reach n, include the next primorial and
apply the induction hypothesis to the quotient. -/
private lemma cover_prefix (k n : ℕ) (hn : 0 < n) (hb : n < 3 * total k) :
    ∃ s ⊆ range k, (∏ i ∈ s, place i) ≤ n ∧ n < 3 * ∏ i ∈ s, place i := by
  induction k generalizing n with
  | zero =>
    simp [total] at hb
    exact ⟨∅, empty_subset _, by simpa using (show 1 ≤ n from hn), by simpa using hb⟩
  | succ k ih =>
    by_cases h : n < 3 * total k
    · obtain ⟨s, hs, hl, hu⟩ := ih n hn h
      exact ⟨s, hs.trans (range_mono (by omega)), hl, hu⟩
    have hp : 0 < place k := lt_of_lt_of_le (by decide) (place_ge k)
    have hl : place k ≤ n := (overlap k).trans (le_of_not_gt h)
    rw [total_step, ← mul_assoc] at hb
    obtain ⟨s, hs, ht, hu⟩ := ih (n / place k) (Nat.div_pos hl hp)
      ((Nat.div_lt_iff_lt_mul hp).mpr hb)
    have hk : k ∉ s := fun hmem => (lt_irrefl k) (mem_range.mp (hs hmem))
    refine ⟨insert k s, insert_subset (mem_range.mpr (by omega))
      (hs.trans (range_mono (by omega))), ?_⟩
    rw [prod_insert hk, mul_comm (place k), ← mul_assoc]
    exact ⟨(Nat.le_div_iff_mul_le hp).mp ht, (Nat.div_lt_iff_lt_mul hp).mp hu⟩

theorem cover {n : ℕ} (hn : 0 < n) : ∃ c, Coin c ∧ c ≤ n ∧ n < 3 * c := by
  obtain ⟨s, _, hl, hu⟩ := cover_prefix n n hn (by have := total_gt n; omega)
  exact ⟨_, ⟨s, rfl⟩, hl, hu⟩

/-- The greatest available summand at the current remainder. -/
noncomputable def pick (n : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest Coin n

theorem greatest {n : ℕ} (hn : 0 < n) :
    IsGreatest {c | Coin c ∧ c ≤ n} (pick n) := by
  classical
  obtain ⟨c, hc, hl, _⟩ := cover hn
  unfold pick
  exact ⟨⟨Nat.findGreatest_spec hl hc, Nat.findGreatest_le n⟩,
    fun _ hx => Nat.le_findGreatest hx.2 hx.1⟩

private lemma pick_bounds {n : ℕ} (hn : 0 < n) :
    pick n ≤ n ∧ n < 3 * pick n := by
  obtain ⟨c, hc, hl, hu⟩ := cover hn
  exact ⟨(greatest hn).1.2, hu.trans_le (Nat.mul_le_mul_left 3 ((greatest hn).2 ⟨hc, hl⟩))⟩

private lemma decreases {n : ℕ} (hn : n ≠ 0) : n - pick n < n := by
  have := pick_bounds (Nat.pos_of_ne_zero hn)
  omega

/-- Subtract one copy at a time, as in the defining greedy sum. -/
noncomputable def greedy (n : ℕ) : List ℕ :=
  if _h : n = 0 then [] else pick n :: greedy (n - pick n)
termination_by n
decreasing_by exact decreases _h

theorem sum_greedy (n : ℕ) : (greedy n).sum = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [greedy]
    split
    · simp_all
    · rename_i h
      rw [List.sum_cons, ih _ (decreases h)]
      have := pick_bounds (Nat.pos_of_ne_zero h)
      omega

private lemma copies_le_sum (c : ℕ) (xs : List ℕ) : xs.count c * c ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.count_cons, List.sum_cons]
    by_cases h : x = c
    · subst x
      simp only [beq_self_eq_true, if_true, add_mul, one_mul]
      omega
    · simp [h]
      omega

/-- A chosen coin can be used at most twice, including any later occurrences. -/
theorem multiplicity (n c : ℕ) : (greedy n).count c ≤ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hz : n = 0
    · rw [greedy, dif_pos hz]
      simp
    by_cases he : pick n = c
    · subst c
      have hs := copies_le_sum (pick n) (greedy n)
      rw [sum_greedy] at hs
      by_contra! hc
      have ht := Nat.mul_le_mul_right (pick n) (show 3 ≤ (greedy n).count (pick n) by omega)
      exact (not_lt.mpr (ht.trans hs)) (pick_bounds (Nat.pos_of_ne_zero hz)).2
    · rw [greedy, dif_neg hz, List.count_cons]
      simpa [he] using ih _ (decreases hz)

noncomputable def maxDigit (n : ℕ) : ℕ :=
  (greedy n).toFinset.sup fun c => (greedy n).count c

theorem maxDigit_le_two (n : ℕ) : maxDigit n ≤ 2 :=
  Finset.sup_le fun c _ => multiplicity n c

private lemma pick_two {n : ℕ} (hl : 2 ≤ n) (hu : n < 6) : pick n = 2 := by
  have hp := greatest (by omega : 0 < n)
  have hc : Coin 2 := ⟨{0}, by simp [place_zero]⟩
  have hb : 2 ≤ pick n := hp.2 ⟨hc, hl⟩
  obtain ⟨s, hs⟩ := hp.1.1
  have h₁ : ∀ i ∈ s, i = 0 := by
    intro i hi
    have ht : place i ≤ pick n := hs ▸ single_le_prod' (fun j _ => by have := place_ge j; omega) hi
    cases i with
    | zero => rfl
    | succ j =>
      have hj : 6 ≤ place (j + 1) := by
        rw [place_step]
        exact Nat.mul_le_mul (place_ge j)
          (show 3 ≤ Nat.nth Nat.Prime (j + 1) from
            le_trans (by omega) (Nat.add_two_le_nth_prime (j + 1)))
      have := hp.1.2
      omega
  rcases s.eq_empty_or_nonempty with he | ⟨i, hi⟩
  · simp [he] at hs
    omega
  · have he : s = {0} := by
      ext j
      rw [mem_singleton]
      exact ⟨h₁ j, fun hj => (show j = i by rw [hj, h₁ i hi]) ▸ hi⟩
    simpa [he, place_zero] using hs

/-- The uniform bound is optimal, as the greedy sum for four is 2 + 2. -/
theorem sharp : maxDigit 4 = 2 := by
  have h₄ : greedy 4 = [2, 2] := by
    rw [greedy, dif_neg (by decide), pick_two (by decide) (by decide)]
    change 2 :: greedy 2 = _
    rw [greedy, dif_neg (by decide), pick_two (by decide) (by decide)]
    change 2 :: 2 :: greedy 0 = _
    rw [greedy, dif_pos rfl]
  simp [maxDigit, h₄]

end GreedyPrimorial
