import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Infinite Hanoi, an exact rank formula and OEIS A391394

We record the contents of one peg during the two recursive transfers
and the intervening move. Finite endpoint sets form nested prefixes
on each parity. Their ranks under doubling have a Fibonacci error term.
-/

namespace HanoiRanks

open Finset Real goldenRatio

inductive Role where
  | source | target | spare

open Role

/-- All configurations of one peg, including time zero. Disk n contributes
2^n while it is present. Before its move it is at the source, after it at
the target. The other disks follow the two transfers of size n. -/
def trace : ℕ → Role → List ℕ
  | 0, _ => [0]
  | n + 1, source => (trace n source).map (2 ^ n + ·) ++ trace n spare
  | n + 1, target => trace n spare ++ (trace n target).map (2 ^ n + ·)
  | n + 1, spare => trace n target ++ trace n source

/-- Endpoint configurations of a transfer of size n. -/
def ends : ℕ → Finset ℕ
  | 0 => {0}
  | 1 => {0, 1}
  | n + 2 => ends n ∪ (ends (n + 1)).image (2 ^ (n + 1) + ·)

theorem ends_succ (n : ℕ) :
    ends (n + 1) = ends (n - 1) ∪ (ends n).image (2 ^ n + ·) := by
  cases n with
  | zero => decide
  | succ n => simp [ends]

theorem trace_mem (n x : ℕ) :
    (x ∈ trace n source ↔ x ∈ ends n) ∧ (x ∈ trace n target ↔ x ∈ ends n) ∧
    (x ∈ trace n spare ↔ x ∈ ends (n - 1)) := by
  induction n generalizing x with
  | zero => simp [trace, ends]
  | succ n ih =>
    rw [ends_succ n, Nat.add_sub_cancel]
    simp only [trace, List.mem_append, List.mem_map, mem_union, mem_image, (ih _).1,
      (ih _).2.1, (ih _).2.2]
    simp [or_comm]

/-- Parity 1 is peg 2 and parity 0 is peg 3. The first disk moves to peg 2. -/
def onPeg (p x : ℕ) : Prop :=
  ∃ n, x ∈ trace n (if n % 2 = p then target else spare)

theorem endpoint (p x : ℕ) (hp : p ≤ 1) :
    onPeg p x ↔ ∃ m, x ∈ ends (2 * m + p) := by
  constructor
  · rintro ⟨n, hn⟩
    split at hn
    · refine ⟨n / 2, ?_⟩
      rw [show 2 * (n / 2) + p = n by omega]
      exact (trace_mem n x).2.1.mp hn
    · have e := (trace_mem n x).2.2.mp hn
      rcases n with _ | n
      · refine ⟨0, ?_⟩
        have hx : x = 0 := by simpa [ends] using e
        subst x
        interval_cases p <;> decide
      · refine ⟨n / 2, ?_⟩
        rwa [show 2 * (n / 2) + p = n + 1 - 1 by omega]
  · rintro ⟨m, hm⟩
    refine ⟨2 * m + p, ?_⟩
    rw [if_pos (by omega : (2 * m + p) % 2 = p)]
    exact (trace_mem _ _).2.1.mpr hm

theorem size_bound {n x : ℕ} (h : x ∈ ends n) : x < 2 ^ n := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    cases n with
    | zero => simp [ends] at h; omega
    | succ n =>
      rw [ends_succ, mem_union, mem_image] at h
      rw [pow_succ]
      rcases h with he | ⟨y, hy, rfl⟩
      · have e := ih (n - 1) (by omega) he
        have f : 2 ^ (n - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      · have e := ih n (by omega) hy
        omega

private theorem low_bound {n x : ℕ} (h : x ∈ ends n) : x < 2 ^ (n + 1) :=
  (size_bound h).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

private theorem blocks (n : ℕ) :
    Disjoint (ends n) ((ends (n + 1)).image (2 ^ (n + 1) + ·)) := by
  apply disjoint_left.mpr
  intro x hx he
  obtain ⟨y, _, rfl⟩ := mem_image.mp he
  have := low_bound hx
  omega

private theorem inj (a : ℕ) : Function.Injective (a + ·) := fun _ _ h => Nat.add_left_cancel h

theorem size (n : ℕ) : (ends n).card = Nat.fib (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n a b =>
    rw [ends, card_union_of_disjoint (blocks n), card_image_of_injective _ (inj _),
      a, b, @Nat.fib_add_two (n + 2)]

private theorem low_iff (n y : ℕ) (h : y < 2 ^ (n + 1)) :
    y ∈ ends (n + 2) ↔ y ∈ ends n := by
  rw [ends, mem_union, mem_image]
  exact or_iff_left (by rintro ⟨w, _, he⟩; omega)

private theorem zero_mem (n : ℕ) : 0 ∈ ends n := by
  induction n using Nat.twoStepInduction with
  | zero | one => decide
  | more n a _ => exact (low_iff n 0 (by positivity)).mpr a

theorem infinite (p : ℕ) (hp : p ≤ 1) : (Set.ofPred (onPeg p)).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro a
  refine ⟨2 ^ (2 * a + p + 1), (endpoint p _ hp).mpr ⟨a + 1, ?_⟩, ?_⟩
  · rw [show 2 * (a + 1) + p = 2 * a + p + 2 by omega, ends]
    exact mem_union_right _ (mem_image.mpr ⟨0, zero_mem _, Nat.add_zero _⟩)
  · have := Nat.lt_two_pow_self (n := 2 * a + p + 1)
    omega

private theorem stable (p m k y : ℕ) (h : y < 2 ^ (2 * m + p)) :
    y ∈ ends (2 * (m + k) + p) ↔ y ∈ ends (2 * m + p) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (m + (k + 1)) + p = 2 * (m + k) + p + 2 by omega]
    exact (low_iff _ y (h.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).trans ih

theorem prefix_iff (p m y : ℕ) (hp : p ≤ 1) (h : y < 2 ^ (2 * m + p)) :
    onPeg p y ↔ y ∈ ends (2 * m + p) := by
  rw [endpoint p y hp]
  refine ⟨?_, fun he => ⟨m, he⟩⟩
  rintro ⟨t, ht⟩
  rcases le_total m t with e | e
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le e
    exact (stable p m k y h).mp ht
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le e
    exact (stable p t k y (size_bound ht)).mpr ht

/-- Zero-based rank in the finite endpoint set. -/
def rank (n x : ℕ) := #{y ∈ ends n | y < x}

theorem count_eq (p m x : ℕ) (hp : p ≤ 1) (hx : x ∈ ends (2 * m + p)) :
    @Nat.count (onPeg p) (Classical.decPred _) x = rank (2 * m + p) x := by
  classical
  rw [Nat.count_eq_card_filter_range, rank]
  congr 1
  ext y
  simp only [mem_filter, mem_range]
  by_cases hy : y < x
  · simp [hy, prefix_iff p m y hp (hy.trans (size_bound hx))]
  · simp [hy]


private theorem rank_low (n x : ℕ) (h : x ∈ ends n) : rank (n + 2) x = rank n x := by
  unfold rank
  congr 1
  ext y
  by_cases hy : y < x
  · simp [hy, low_iff n y (hy.trans (low_bound h))]
  · simp [hy]

private theorem rank_high (n x : ℕ) :
    rank (n + 2) (2 ^ (n + 1) + x) = Nat.fib (n + 2) + rank (n + 1) x := by
  unfold rank
  rw [ends, filter_union, card_union_of_disjoint
    ((blocks n).mono (filter_subset _ _) (filter_subset _ _))]
  rw [filter_true_of_mem (fun y hy => (low_bound hy).trans_le (Nat.le_add_right _ x)),
    size, filter_image, card_image_of_injective _ (inj _)]
  simp

theorem double_mem (n x : ℕ) (hx : x ∈ ends n) : 2 * x ∈ ends (n + 1) := by
  induction n using Nat.twoStepInduction generalizing x with
  | zero => simp [ends] at hx; subst x; decide
  | one =>
    have e : x = 0 ∨ x = 1 := by simpa [ends] using hx
    rcases e with rfl | rfl <;> decide
  | more n a b =>
    rw [ends, mem_union, mem_image] at hx
    rw [ends, mem_union, mem_image]
    rcases hx with h | ⟨y, hy, rfl⟩
    · exact Or.inl (a x h)
    · refine Or.inr ⟨2 * y, b y hy, ?_⟩
      rw [pow_succ]
      ring

/-- Rounding error of the doubled code's zero-based rank. -/
noncomputable def err (n x : ℕ) : ℝ :=
  (rank (n + 1) (2 * x) : ℝ) - φ * rank n x

private theorem err_low (n x : ℕ) (h : x ∈ ends n) : err (n + 2) x = err n x := by
  unfold err
  rw [rank_low _ _ (double_mem _ _ h), rank_low _ _ h]

private theorem err_high (n x : ℕ) :
    err (n + 2) (2 ^ (n + 1) + x) = err (n + 1) x + ψ ^ (n + 2) := by
  unfold err
  rw [show 2 * (2 ^ (n + 1) + x) = 2 ^ (n + 2) + 2 * x by rw [pow_succ]; ring,
    rank_high (n + 1), rank_high n, ← fib_succ_sub_goldenRatio_mul_fib]
  push_cast
  ring


private theorem golden_window : 161803 / 100000 < φ ∧ φ < 161804 / 100000 := by
  constructor <;> nlinarith [goldenRatio_sq, one_lt_goldenRatio]

private def Window (z : ℝ) := 1 - φ ≤ z ∧ z ≤ 2 - φ

private theorem blend {u v t : ℝ} (a : Window u) (b : Window (u - v))
    (ht : 0 ≤ t) (ht' : t ≤ 1) : Window (u - t * v) := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  constructor
  · linear_combination (1 - t) * a₁ + t * b₁
  · linear_combination (1 - t) * a₂ + t * b₂

private def Good (n x : ℕ) : Prop := Window (err n x) ∧ Window (err n x - ψ ^ n)

private theorem small (n x : ℕ) (hn : n = 2 ∨ n = 3) (hx : x ∈ ends n) : Good n x := by
  have base : ∀ k ∈ ({2, 3} : Finset ℕ), ∀ y ∈ ends k,
      (k = 2 ∧ ((rank k y, rank (k + 1) (2 * y)) ∈
        ([(0, 0), (1, 2), (2, 3)] : List (ℕ × ℕ)))) ∨
      (k = 3 ∧ ((rank k y, rank (k + 1) (2 * y)) ∈
        ([(0, 0), (1, 1), (2, 3), (3, 5), (4, 6)] : List (ℕ × ℕ)))) := by decide
  have e := base n (by simpa using hn) x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at e
  obtain ⟨l, u⟩ := golden_window
  have h2 : ψ ^ 2 = 2 - φ := by rw [goldenConj_sq]; linarith [goldenRatio_add_goldenConj]
  have h3 : ψ ^ 3 = 3 - 2 * φ := by
    rw [pow_succ, goldenConj_sq]
    linarith [goldenConj_sq, goldenRatio_add_goldenConj]
  rcases e with ⟨h, e⟩ | ⟨h, e⟩
  · unfold Good Window err
    rw [h] at *
    rcases e with ⟨f, g⟩ | ⟨f, g⟩ | ⟨f, g⟩ <;>
      rw [f, g, h2] <;> push_cast <;> constructor <;> constructor <;> linarith
  · unfold Good Window err
    rw [h] at *
    rcases e with ⟨f, g⟩ | ⟨f, g⟩ | ⟨f, g⟩ | ⟨f, g⟩ | ⟨f, g⟩ <;>
      rw [f, g, h3] <;> push_cast <;> constructor <;> constructor <;> linarith

private theorem good (n x : ℕ) (hn : 2 ≤ n) (hx : x ∈ ends n) : Good n x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases h : n ≤ 3
    · exact small _ _ (by omega) hx
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n from hn)
    rw [ends, mem_union, mem_image] at hx
    rcases hx with e | ⟨y, hy, rfl⟩
    · have z := ih k (by omega) x (by omega) e
      unfold Good
      rw [err_low _ _ e, pow_add, mul_comm (ψ ^ k)]
      exact ⟨z.1, blend z.1 z.2 (sq_nonneg _) (by linarith [goldenConj_sq, goldenConj_neg])⟩
    · have z := ih (k + 1) (by omega) y (by omega) hy
      unfold Good
      rw [err_high, add_sub_cancel_right, pow_succ ψ (k + 1), mul_comm (ψ ^ (k + 1))]
      refine ⟨?_, z.1⟩
      simpa using blend z.1 z.2 (neg_nonneg.mpr goldenConj_neg.le)
        (by linarith [neg_one_lt_goldenConj])


private theorem odd_neg (m : ℕ) : ψ ^ (2 * m + 1) < 0 := by
  rw [pow_succ, pow_mul]
  exact mul_neg_of_pos_of_neg (pow_pos (sq_pos_of_ne_zero goldenConj_ne_zero) _) goldenConj_neg

/-- The upper endpoint is excluded on the odd chain. Move up two sizes
first, so the error estimate also applies to the one-disk transfer. -/
theorem odd_bounds (m x : ℕ) (hx : x ∈ ends (2 * m + 1)) :
    1 - φ ≤ err (2 * m + 1) x ∧ err (2 * m + 1) x < 2 - φ := by
  have hz := good (2 * m + 1 + 2) x (by omega)
    ((low_iff _ _ (low_bound hx)).mpr hx)
  unfold Good at hz
  rw [err_low _ _ hx, show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by omega] at hz
  exact ⟨hz.1.1, by linarith [hz.2.2, odd_neg (m + 1)]⟩

/-- A165404 starts at index zero. A391394 starts at index one. -/
noncomputable def pinTwo (i : ℕ) := Nat.nth (onPeg 1) i
noncomputable def pinThree (j : ℕ) := Nat.nth (onPeg 0) (j - 1)

noncomputable def proposed (n : ℕ) := ⌊(n : ℝ) * φ - 1 / 4⌋₊
noncomputable def correct (n : ℕ) := ⌈2 + ((n : ℝ) - 2) * φ⌉₊

theorem finite_rank (m x : ℕ) (hx : x ∈ ends (2 * m + 1)) :
    correct (rank (2 * m + 1) x + 1) = rank (2 * m + 2) (2 * x) + 1 := by
  obtain ⟨a, b⟩ := odd_bounds _ _ hx
  unfold err at a b
  apply (Nat.ceil_eq_iff (Nat.succ_ne_zero _)).mpr
  rw [Nat.succ_sub_one]
  push_cast
  constructor <;> linarith

private theorem pin_three_rank (m x : ℕ) (hx : x ∈ ends (2 * m)) :
    pinThree (rank (2 * m) x + 1) = x := by
  classical
  unfold pinThree
  have e := count_eq 0 m x (by decide) hx
  rw [Nat.add_zero] at e
  rw [Nat.add_sub_cancel, ← e]
  exact Nat.nth_count ((endpoint 0 _ (by decide)).mpr ⟨m, hx⟩)

theorem rank_formula (n : ℕ) (hn : 0 < n) :
    pinThree (correct n) = 2 * pinTwo (n - 1) := by
  classical
  let x := pinTwo (n - 1)
  have h : onPeg 1 x := Nat.nth_mem_of_infinite (infinite 1 (by decide)) _
  obtain ⟨m, hx⟩ := (endpoint _ _ (by decide : 1 ≤ 1)).mp h
  have he : rank (2 * m + 1) x + 1 = n := by
    rw [← count_eq 1 m x (by decide) hx]
    exact (congrArg (· + 1) (Nat.count_nth_of_infinite (infinite 1 (by decide)) (n - 1))).trans
      (Nat.sub_add_cancel hn)
  have e := finite_rank _ _ hx
  rw [he, show 2 * m + 2 = 2 * (m + 1) by omega] at e
  rw [e]
  apply pin_three_rank
  rw [show 2 * (m + 1) = 2 * m + 1 + 1 by omega]
  exact double_mem _ _ hx


private theorem ninth_bound (m : ℕ) :
    55 - 34 * φ ≤ ψ ^ (2 * m + 9) ∧ ψ ^ (2 * m + 9) < 0 := by
  have a := odd_neg 4
  have b : ψ ^ 9 = 55 - 34 * φ := by
    rw [← fib_succ_sub_goldenRatio_mul_fib, show Nat.fib (9 + 1) = 55 by decide,
      show Nat.fib 9 = 34 by decide]
    push_cast
    ring
  constructor
  · rw [← b, pow_add, pow_mul]
    have e : (ψ ^ 2) ^ m ≤ 1 := pow_le_one₀ (sq_nonneg _) (by
      linarith [goldenConj_sq, goldenConj_neg])
    simpa only [one_mul] using mul_le_mul_of_nonpos_right e (show ψ ^ 9 ≤ 0 from a.le)
  · rw [show 2 * m + 9 = 2 * (m + 4) + 1 by omega]
    exact odd_neg _

theorem failed_indices (m : ℕ) :
    proposed (Nat.fib (2 * m + 9) + 2) = Nat.fib (2 * m + 10) + 2 ∧
    correct (Nat.fib (2 * m + 9) + 2) = Nat.fib (2 * m + 10) + 3 := by
  have e := fib_succ_sub_goldenRatio_mul_fib (2 * m + 9)
  rw [show 2 * m + 9 + 1 = 2 * m + 10 by omega] at e
  obtain ⟨h, k⟩ := ninth_bound m
  obtain ⟨l, u⟩ := golden_window
  unfold proposed correct
  constructor
  · apply (Nat.floor_eq_iff ?_).mpr
    · push_cast
      constructor <;> linarith
    · push_cast
      have : 0 ≤ (Nat.fib (2 * m + 9) : ℝ) * φ := by positivity
      linarith
  · apply (Nat.ceil_eq_iff (by omega : Nat.fib (2 * m + 10) + 3 ≠ 0)).mpr
    rw [show Nat.fib (2 * m + 10) + 3 - 1 = Nat.fib (2 * m + 10) + 2 by omega]
    push_cast
    constructor <;> linarith

theorem failures (m : ℕ) :
    let n := Nat.fib (2 * m + 9) + 2
    pinThree (proposed n) < 2 * pinTwo (n - 1) := by
  intro n
  rw [← rank_formula n (by unfold n; omega)]
  unfold pinThree n
  obtain ⟨a, b⟩ := failed_indices m
  rw [a, b]
  exact Nat.nth_strictMono (infinite 0 (by decide)) (by omega)

theorem arbitrarily_large (M : ℕ) :
    ∃ n > M, pinThree (proposed n) ≠ 2 * pinTwo (n - 1) := by
  refine ⟨Nat.fib (2 * M + 9) + 2, ?_, (failures M).ne⟩
  have := Nat.le_fib_self (show 5 ≤ 2 * M + 9 by omega)
  omega


private theorem jump (n x : ℕ) (hx : x ∈ ends (n + 1)) :
    2 ^ (n + 1) + x ∈ ends (n + 2) := by
  rw [ends]
  exact mem_union_right _ (mem_image_of_mem _ hx)

private theorem extend_rank (n x : ℕ) (hx : x ∈ ends n) (k : ℕ) :
    x ∈ ends (n + 2 * k) ∧ rank (n + 2 * k) x = rank n x := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [show n + 2 * (k + 1) = n + 2 * k + 2 by omega]
    exact ⟨(low_iff _ _ (low_bound ih.1)).mpr ih.1, (rank_low _ _ ih.1).trans ih.2⟩

/-- Explicit witness with both original offsets. -/
theorem counterexample :
    proposed 36 = 57 ∧ pinThree 57 = 513 ∧ pinTwo 35 = 258 ∧ pinThree 58 = 516 := by
  classical
  have p : proposed 36 = 57 := (failed_indices 0).1
  have u := extend_rank 1 1 (by decide) 4
  have v := extend_rank 2 2 (by decide) 3
  have a : pinThree 57 = 513 := by
    have r : rank (8 + 2) (2 ^ (8 + 1) + 1) + 1 = 57 := by
      rw [rank_high, show rank (8 + 1) 1 = rank 1 1 from u.2]
      decide
    rw [← r]
    exact pin_three_rank 5 _ (jump 8 1 u.1)
  have b : pinTwo 35 = 258 := by
    have h : 258 ∈ ends (2 * 4 + 1) := jump 7 2 v.1
    have r : rank (7 + 2) (2 ^ (7 + 1) + 2) = 35 := by
      rw [rank_high, show rank (7 + 1) 2 = rank 2 2 from v.2]
      decide
    have hr : rank (2 * 4 + 1) 258 = 35 := r
    rw [← count_eq 1 4 258 (by decide) h] at hr
    unfold pinTwo
    rw [← hr]
    exact Nat.nth_count ((endpoint 1 258 (by decide)).mpr ⟨4, h⟩)
  refine ⟨p, a, b, ?_⟩
  have e := rank_formula 36 (by decide)
  rw [show correct 36 = 58 from (failed_indices 0).2, show 36 - 1 = 35 by decide, b] at e
  exact e


/-! ## The original description of A165404

An odd-order Hilbert square starts rightwards. Coordinates are row, column.
Base-four words keep leading zeros. The last quadrant reverses both
coordinates and swaps their roles.
-/

def hilbert : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | k + 1, i, j =>
    if i < 2 ^ k then
      if j < 2 ^ k then 0 :: hilbert k j i
      else 1 :: hilbert k i (j - 2 ^ k)
    else
      if j < 2 ^ k then 3 :: hilbert k (2 ^ k - 1 - j) (2 ^ k - 1 - (i - 2 ^ k))
      else 2 :: hilbert k (i - 2 ^ k) (j - 2 ^ k)

/-- The digits of the interleaved index at (0,x). -/
def mortonRow : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, x =>
    if x < 2 ^ k then 0 :: mortonRow k x else 1 :: mortonRow k (x - 2 ^ k)

theorem axes (k x : ℕ) (hx : x < 2 ^ k) :
    (hilbert k 0 x = mortonRow k x ↔ x ∈ ends k) ∧
    (hilbert k x 0 = mortonRow k x ↔ x ∈ ends (k - 1)) := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    simp [this, hilbert, mortonRow, ends]
  | succ k ih =>
    have hp : 0 < 2 ^ k := by positivity
    have hl (y : ℕ) (hy : y ∈ ends (k - 1)) : y < 2 ^ k :=
      (size_bound hy).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [ends_succ, Nat.add_sub_cancel, mem_union, mem_image]
    by_cases he : x < 2 ^ k
    · have hn : ¬ ∃ y ∈ ends k, 2 ^ k + y = x := by rintro ⟨y, _, e⟩; omega
      simp [hilbert, mortonRow, he, hp, hn, (ih x he).1, (ih x he).2]
    · have hr : x - 2 ^ k < 2 ^ k := by rw [pow_succ] at hx; omega
      have hn : x ∉ ends (k - 1) := fun e => he (hl _ e)
      have hm : x ∉ ends k := fun e => he (size_bound e)
      have hi : (∃ y ∈ ends k, 2 ^ k + y = x) ↔ x - 2 ^ k ∈ ends k := by
        constructor
        · rintro ⟨y, hy, rfl⟩
          simpa using hy
        · exact fun h => ⟨_, h, Nat.add_sub_of_le (by omega)⟩
      simp [hilbert, mortonRow, he, hp, hn, hm, hi, (ih _ hr).1]

def topZeros (x : ℕ) : Prop :=
  ∃ m : ℕ, x < 2 ^ (2 * m + 1) ∧ hilbert (2 * m + 1) 0 x = mortonRow (2 * m + 1) x

theorem topZeros_eq : topZeros = onPeg 1 := by
  funext x
  apply propext
  rw [endpoint 1 x (by decide)]
  constructor
  · rintro ⟨m, h, e⟩
    exact ⟨m, (axes _ _ h).1.mp e⟩
  · rintro ⟨m, h⟩
    exact ⟨m, size_bound h, (axes _ _ (size_bound h)).1.mpr h⟩

theorem disproof :
    ¬ ∀ n : ℕ, 1 ≤ n → pinThree (proposed n) = 2 * Nat.nth topZeros (n - 1) := by
  rw [topZeros_eq]
  intro h
  exact (failures 0).ne (h 36 (by decide))

end HanoiRanks
