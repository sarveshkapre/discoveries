import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integer means under the signed greedy rule (OEIS A293835–7)

After 16 terms, every return to zero is a restart with an initial
interval of magnitudes used. From length t the next return is at 3t + 1.
-/

namespace GreedyMeans

structure State where
  seen : List ℕ
  total : ℤ
  deriving DecidableEq

def State.push (s : State) (z : ℤ) : State := ⟨z.natAbs :: s.seen, s.total + z⟩

/-- At length n the denominator after the next insertion is n+1. -/
def Legal (s : State) (n : ℕ) (z : ℤ) : Prop :=
  z.natAbs ∉ s.seen ∧ ((n : ℤ) + 1) ∣ s.total + z

instance (s : State) (n : ℕ) (z : ℤ) : Decidable (Legal s n z) := by
  unfold Legal
  infer_instance

/-- Candidate order 0, 1, -1, 2, -2, ... including the positive tie-break. -/
def candidate (i : ℕ) : ℤ := if i % 2 = 0 then -((i / 2 : ℕ) : ℤ) else ↑(i / 2 + 1 : ℕ)
def rank (z : ℤ) : ℕ := if z < 0 then 2 * z.natAbs else 2 * z.natAbs - 1

private lemma inverse (z : ℤ) : candidate (rank z) = z := by
  unfold rank candidate
  split_ifs <;> omega

private lemma reverse (i : ℕ) : rank (candidate i) = i := by
  unfold candidate rank
  split_ifs <;> omega

private lemma exists_legal (s : State) (n : ℕ) : ∃ i, Legal s n (candidate i) := by
  let k := s.seen.sum + s.total.natAbs + 1
  let z := ((n : ℤ) + 1) * k - s.total
  refine ⟨rank z, ?_⟩
  rw [inverse]
  constructor
  · intro h
    have hu := List.le_sum_of_mem h
    have := Int.mul_nonneg (Int.natCast_nonneg n) (Int.natCast_nonneg k)
    unfold z at hu
    rw [add_mul, one_mul] at hu
    unfold k at *
    omega
  · exact ⟨k, by unfold z; ring⟩

def next (s : State) (n : ℕ) := candidate (Nat.find (exists_legal s n))

private lemma choose {s : State} {n : ℕ} {z : ℤ} (ok : Legal s n z)
    (first : ∀ y : ℤ, rank y < rank z → ¬ Legal s n y) : next s n = z := by
  have eq : Nat.find (exists_legal s n) = rank z := by
    rw [Nat.find_eq_iff]
    exact ⟨by rwa [inverse], fun i hi => first _ (by rwa [reverse])⟩
  rw [next, eq, inverse]

/-- The first term is prescribed. All later choices minimize rank. -/
def state : ℕ → State
  | 0 => ⟨[], 0⟩
  | 1 => ⟨[1], 1⟩
  | n + 2 => (state (n + 1)).push (next (state (n + 1)) (n + 1))

theorem advance {n : ℕ} (hn : 0 < n) :
    state (n + 1) = (state n).push (next (state n) n) := by
  cases n
  · omega
  · rfl

private def initial : List ℤ := [1, 3, 2, 6, -7, -5, 0, 8, 10, 12, 14, 4, -9, -11, -13, -15]
private def sample (n : ℕ) := (initial.take n).foldl State.push ⟨[], 0⟩

private def Certificate (j : Fin 15) : Prop :=
  let n := j.val + 1
  let x := initial[n]!
  Legal (sample n) n x ∧
  (∀ i : Fin (rank x), ¬ Legal (sample n) n (candidate i.val)) ∧
  sample (n + 1) = (sample n).push x

instance (j : Fin 15) : Decidable (Certificate j) := by
  unfold Certificate
  dsimp only
  infer_instance

private lemma certified : ∀ j : Fin 15, Certificate j := by decide +kernel

private lemma start (n : ℕ) (hn : n ≤ 16) : state n = sample n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n = 0
    · subst n
      rfl
    have ⟨ok, minimal, update⟩ := certified ⟨n - 1, by omega⟩
    simp only [show n - 1 + 1 = n by omega] at ok minimal update
    rw [advance (by omega), ih (by omega), choose ok, update]
    intro y hy
    simpa only [inverse] using
      minimal ⟨rank y, by rwa [Nat.sub_add_cancel (show 1 ≤ n by omega)]⟩

/-- Two divisible sums in a short interval differ by at most one denominator. -/
private lemma alternatives {N S a y : ℤ} (hN : 0 < N) (ha : N ∣ S + a)
    (hy : N ∣ S + y) (lo : a - 2 * N < y) (hi : y < a + N) :
    y = a - N ∨ y = a := by
  obtain ⟨q, hq⟩ := dvd_sub hy ha
  have lower : -1 ≤ q := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (show q ≤ -2 by omega) hN.le
    linarith
  have upper : q ≤ 0 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) hN.le
    linarith
  rcases (show q = -1 ∨ q = 0 by omega) with rfl | rfl
  · left
    linarith
  · right
    linarith

def Reset (t : ℕ) : Prop :=
  (state t).total = 0 ∧ ∀ x, x ∈ (state t).seen ↔ x < t

private def Rising (t r : ℕ) : Prop :=
  (state (t + r)).total = ((t : ℤ) + r) * r ∧
    ∀ x, x ∈ (state (t + r)).seen ↔ x < t ∨ (x < t + 2 * r ∧ (x - t) % 2 = 1)

private def Falling (t r : ℕ) : Prop :=
  (state (2 * t + 1 + r)).total = (2 * (t : ℤ) + 1 + r) * (t - (r : ℤ)) ∧
    ∀ x, x ∈ (state (2 * t + 1 + r)).seen ↔ x ≤ t + 2 * r ∨ (x < 3 * t ∧ (x - t) % 2 = 1)

theorem reset16 : Reset 16 := by
  unfold Reset
  rw [start _ le_rfl]
  constructor
  · decide +kernel
  intro x
  change x ∈ [15, 13, 11, 9, 4, 14, 12, 10, 8, 0, 5, 7, 6, 2, 3, 1] ↔ x < 16
  simp
  omega

private lemma rise_choice {t r : ℕ} (hr : r < t) (h : Rising t r) :
    next (state (t + r)) (t + r) = (t : ℤ) + 2 * r + 1 := by
  obtain ⟨mass, seen⟩ := h
  have hd : (↑(t + r) + 1 : ℤ) ∣ (state (t + r)).total + r :=
    ⟨r, by rw [mass]; push_cast; ring⟩
  apply choose
  · constructor
    · rw [seen]
      omega
    · exact ⟨(r : ℤ) + 1, by rw [mass]; push_cast; ring⟩
  rintro y hy ⟨fresh, valid⟩
  have size : -(t : ℤ) - 2 * r ≤ y ∧ y ≤ (t : ℤ) + 2 * r := by
    unfold rank at hy
    split_ifs at hy <;> omega
  have choices := alternatives (by omega) hd valid (by omega) (by omega)
  rw [seen] at fresh
  omega

private lemma rise {t : ℕ} (start : Reset t) (r : ℕ) (hr : r ≤ t) :
    Rising t r := by
  induction r with
  | zero =>
    obtain ⟨mass, seen⟩ := start
    simp only [Rising, Nat.add_zero, mass, Nat.cast_zero, mul_zero, true_and, seen]
    intro x
    omega
  | succ r ih =>
    have old := ih (by omega)
    have choice := rise_choice hr old
    obtain ⟨mass, seen⟩ := old
    unfold Rising
    rw [← Nat.add_assoc, advance (by omega), choice]
    constructor
    · simp only [State.push, mass, Nat.cast_succ]
      ring
    · intro x
      simp only [State.push, List.mem_cons, seen]
      omega

private lemma peak {t : ℕ} (ht : 0 < t) (start : Reset t) : Falling t 0 := by
  have h := rise start t le_rfl
  rw [Rising, ← two_mul] at h
  obtain ⟨mass, seen⟩ := h
  have hd : (↑(2 * t) + 1 : ℤ) ∣ (state (2 * t)).total + t :=
    ⟨t, by rw [mass]; push_cast; ring⟩
  have middle : next (state (2 * t)) (2 * t) = (t : ℤ) := by
    apply choose ⟨by rw [seen]; omega, hd⟩
    rintro y hy ⟨fresh, _⟩
    rw [seen] at fresh
    unfold rank at hy
    split_ifs at hy <;> omega
  unfold Falling
  rw [Nat.add_zero, advance (by omega), middle]
  constructor
  · simp only [State.push, mass, Nat.cast_zero]
    ring
  · intro x
    simp only [State.push, List.mem_cons, seen]
    omega

private lemma fall_choice {t r : ℕ} (hr : r < t) (h : Falling t r) :
    next (state (2 * t + 1 + r)) (2 * t + 1 + r) = -((t : ℤ) + 2 * r + 2) := by
  obtain ⟨mass, seen⟩ := h
  have hd : (↑(2 * t + 1 + r) + 1 : ℤ) ∣ (state (2 * t + 1 + r)).total + (t - (r : ℤ)) :=
    ⟨t - (r : ℤ), by rw [mass]; push_cast; ring⟩
  apply choose
  · constructor
    · rw [seen]
      omega
    · exact ⟨(t : ℤ) - r - 1, by rw [mass]; push_cast; ring⟩
  rintro y hy ⟨fresh, valid⟩
  have size : -(t : ℤ) - 2 * r - 2 < y ∧ y ≤ (t : ℤ) + 2 * r + 2 := by
    unfold rank at hy
    split_ifs at hy <;> omega
  have choices := alternatives (by omega) hd valid (by omega) (by omega)
  rw [seen] at fresh
  omega

private lemma fall {t : ℕ} (ht : 0 < t) (start : Reset t) (r : ℕ) (hr : r ≤ t) :
    Falling t r := by
  induction r with
  | zero => exact peak ht start
  | succ r ih =>
    have old := ih (by omega)
    have choice := fall_choice hr old
    obtain ⟨mass, seen⟩ := old
    unfold Falling
    rw [← Nat.add_assoc, advance (by omega), choice]
    constructor
    · simp only [State.push, mass, Nat.cast_succ]
      ring
    · intro x
      simp only [State.push, List.mem_cons, seen]
      omega

/-- The entire next block, including the exact greedy choices. -/
theorem block {t : ℕ} (ht : 0 < t) (h : Reset t) {r : ℕ} (hr : r < t) :
    next (state (t + r)) (t + r) = (t : ℤ) + 2 * r + 1 ∧
    next (state (2 * t)) (2 * t) = (t : ℤ) ∧
    next (state (2 * t + 1 + r)) (2 * t + 1 + r) = -((t : ℤ) + 2 * r + 2) := by
  refine ⟨rise_choice hr (rise h _ hr.le), ?_, fall_choice hr (fall ht h _ hr.le)⟩
  have hm := (peak ht h).1
  have hu := (rise h t le_rfl).1
  rw [Nat.add_zero, advance (by omega)] at hm
  rw [← two_mul] at hu
  simp only [State.push, hu, Nat.cast_zero] at hm
  linarith

theorem restart {t : ℕ} (ht : 0 < t) (h : Reset t) : Reset (3 * t + 1) := by
  have ⟨mass, seen⟩ := fall ht h t le_rfl
  unfold Reset
  rw [show 3 * t + 1 = 2 * t + 1 + t by omega, mass, sub_self, mul_zero]
  refine ⟨rfl, fun x => ?_⟩
  rw [seen]
  omega

theorem positive_inside {t n : ℕ} (ht : 0 < t) (h : Reset t) (lo : t < n)
    (hi : n < 3 * t + 1) : 0 < (state n).total := by
  by_cases early : n ≤ 2 * t
  · have mass := (rise h (n - t) (by omega)).1
    rw [show t + (n - t) = n by omega] at mass
    rw [mass]
    exact mul_pos (by omega) (by omega)
  · have mass := (fall ht h (n - (2 * t + 1)) (by omega)).1
    rw [show 2 * t + 1 + (n - (2 * t + 1)) = n by omega] at mass
    rw [mass]
    exact mul_pos (by omega) (by omega)

def checkpoint : ℕ → ℕ
  | 0 => 16
  | j + 1 => 3 * checkpoint j + 1

theorem returns (j : ℕ) : 16 ≤ checkpoint j ∧ Reset (checkpoint j) := by
  induction j with
  | zero => exact ⟨le_rfl, reset16⟩
  | succ j ih =>
    rw [checkpoint]
    exact ⟨by omega, restart (by omega) ih.2⟩

private lemma cover (n : ℕ) (hn : 16 ≤ n) :
    ∃ j, checkpoint j ≤ n ∧ n < checkpoint (j + 1) := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨0, le_rfl, by decide⟩
  | succ n hn ih =>
    obtain ⟨j, lo, hi⟩ := ih
    by_cases e : n + 1 = checkpoint (j + 1)
    · exact ⟨j + 1, e.ge, by rw [checkpoint]; omega⟩
    · exact ⟨j, by omega, by omega⟩

private lemma small (n : ℕ) (hn : n < 16) :
    0 ≤ (state n).total ∧ ((state n).total = 0 ↔ n = 0 ∨ n = 6 ∨ n = 7) := by
  have check : ∀ i : Fin 16, 0 ≤ (sample i.val).total ∧
      ((sample i.val).total = 0 ↔ i.val = 0 ∨ i.val = 6 ∨ i.val = 7) := by decide +kernel
  rw [start n hn.le]
  exact check ⟨n, hn⟩

/-- A293836, including the convention of an empty sum at n=0. -/
theorem nonnegative (n : ℕ) : 0 ≤ (state n).total := by
  by_cases hn : n < 16
  · exact (small n hn).1
  obtain ⟨j, lo, hi⟩ := cover n (by omega)
  obtain ⟨ht, h⟩ := returns j
  rcases lo.eq_or_lt with rfl | lt
  · exact h.1.ge
  exact (positive_inside (by omega) h lt hi).le

theorem zeros (n : ℕ) :
    (state n).total = 0 ↔ n = 0 ∨ n = 6 ∨ n = 7 ∨ ∃ j, n = checkpoint j := by
  constructor
  · intro zero
    by_cases hn : n < 16
    · have := (small n hn).2.mp zero
      omega
    obtain ⟨j, lo, hi⟩ := cover n (by omega)
    obtain ⟨ht, h⟩ := returns j
    have eq : n = checkpoint j := by
      by_contra ne
      have := positive_inside (by omega) h (lt_of_le_of_ne lo (Ne.symm ne)) hi
      omega
    exact .inr (.inr (.inr ⟨j, eq⟩))
  · rintro (rfl | rfl | rfl | ⟨j, rfl⟩)
    · rfl
    · exact (small _ (by decide : 6 < 16)).2.mpr (by decide)
    · exact (small _ (by decide : 7 < 16)).2.mpr (by decide)
    · exact (returns j).2.1

/-- An explicit comparison with the source's order of preference. -/
theorem precedes (y z : ℤ) : rank y < rank z ↔
    y.natAbs < z.natAbs ∨ (y.natAbs = z.natAbs ∧ y > z) := by
  unfold rank
  split_ifs <;> omega

theorem greedy (s : State) (n : ℕ) : Legal s n (next s n) ∧
    ∀ y : ℤ, Legal s n y → rank (next s n) ≤ rank y := by
  refine ⟨Nat.find_spec (exists_legal s n), fun y hy => ?_⟩
  rw [next, reverse]
  exact Nat.find_min' (exists_legal s n) (by rwa [inverse])

def term : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => next (state (n + 1)) (n + 1)

theorem total_eq (n : ℕ) : (state n).total = ∑ i ∈ Finset.range n, term (i + 1) := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    cases n <;> rfl

theorem partial_sums (n : ℕ) : 0 ≤ ∑ i ∈ Finset.range n, term (i + 1) := by
  rw [← total_eq]
  exact nonnegative n

end GreedyMeans
