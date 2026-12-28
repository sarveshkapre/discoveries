import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.Commute

/-! # The lexicographically first sequence with divisible alternating sums

Index zero is ignored. All constraints and all comparisons use positive indices.
-/

namespace AlternatingGreedy

open Finset

def alt (f : ℕ → ℕ) (n : ℕ) : ℤ :=
  ∑ i ∈ range n, (-1 : ℤ) ^ (i + 1) * f (i + 1)

structure Admissible (f : ℕ → ℕ) : Prop where
  pos : ∀ i, 0 < i → 0 < f i
  distinct : ∀ i j, 0 < i → i < j → f i ≠ f j
  divides : ∀ n : ℕ, 0 < n → (n : ℤ) ∣ alt f n

/-- Minimal at any first index of disagreement with another admissible sequence. -/
def Earliest (f : ℕ → ℕ) : Prop :=
  Admissible f ∧ ∀ g, Admissible g → ∀ n, 0 < n →
    (∀ i, 0 < i → i < n → g i = f i) → f n ≤ g n

def term (n : ℕ) : ℕ :=
  if n % 3 = 0 then n - 1 else if n % 3 = 1 then n else 2 * n - 1

/-- Magnitude of the alternating partial sum. -/
def height (n : ℕ) : ℕ := if n % 3 = 0 then 0 else n

theorem formula (j : ℕ) :
    term (3 * j + 1) = 3 * j + 1 ∧
    term (3 * j + 2) = 6 * j + 3 ∧
    term (3 * j + 3) = 3 * j + 2 := by
  unfold term
  split_ifs <;> omega

private lemma step (n : ℕ) : term (n + 1) = height n + height (n + 1) := by
  unfold term height
  split_ifs <;> omega

theorem alternating_sum (n : ℕ) : alt term n = (-1 : ℤ) ^ n * height n := by
  induction n with
  | zero => simp [alt, height]
  | succ n ih =>
    rw [alt, sum_range_succ, ← alt, ih, step, Nat.cast_add, pow_succ]
    ring

theorem admissible : Admissible term where
  pos n hn := by unfold term; split_ifs <;> omega
  distinct i j hi hj := by unfold term; split_ifs <;> omega
  divides n _ := by
    rw [alternating_sum, height]
    split
    · simp
    · exact dvd_mul_left _ _

private lemma residue {g : ℕ → ℕ} (hg : Admissible g) (n : ℕ)
    (same : ∀ i, 0 < i → i < n + 1 → g i = term i) :
    ((n : ℤ) + 1) ∣ (g (n + 1) : ℤ) - height n := by
  have earlier : alt g n = alt term n := by
    apply sum_congr rfl
    intro i hi
    rw [same (i + 1) (by omega) (Nat.succ_lt_succ (mem_range.mp hi))]
  have h := hg.divides (n + 1) (by omega)
  rw [Nat.cast_succ, alt, sum_range_succ, ← alt, earlier, alternating_sum, pow_succ] at h
  rcases neg_one_pow_eq_or ℤ n with e | e
  · rw [e, show (1 : ℤ) * height n + 1 * -1 * g (n + 1) =
        -((g (n + 1) : ℤ) - height n) by ring, dvd_neg] at h
    exact h
  · rw [e, show (-1 : ℤ) * height n + -1 * -1 * g (n + 1) =
        (g (n + 1) : ℤ) - height n by ring] at h
    exact h

theorem earliest : Earliest term := by
  refine ⟨admissible, ?_⟩
  intro g hg m hm same
  obtain _ | n := m
  · omega
  have hd := residue hg n same
  have pos := hg.pos (n + 1) (by omega)
  by_contra! smaller
  have eq : (g (n + 1) : ℤ) - height n = 0 := by
    by_contra ne
    have := Int.natAbs_le_of_dvd_ne_zero hd ne
    unfold term at smaller
    unfold height at *
    split_ifs at * <;> omega
  by_cases h : n % 3 = 1
  · have hp : 0 < n := by omega
    have old := same n hp (by omega)
    have fresh := hg.distinct n (n + 1) hp (by omega)
    rw [old, term, if_neg (by omega), if_pos h] at fresh
    rw [height, if_neg (by omega)] at eq
    omega
  unfold term at smaller
  unfold height at eq
  split_ifs at * <;> omega

theorem unique {f : ℕ → ℕ} (hf : Earliest f) : ∀ n, 0 < n → f n = term n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    exact le_antisymm
      (hf.2 term admissible n hn fun i hi hlt => (ih i hlt hi).symm)
      (earliest.2 f hf.1 n hn fun i hi hlt => ih i hlt hi)

/-- The missing positive integers are exactly the multiples of six. -/
theorem image (m : ℕ) : (∃ n, 0 < n ∧ term n = m) ↔ m % 6 ≠ 0 := by
  constructor
  · rintro ⟨n, hn, rfl⟩
    unfold term
    split_ifs <;> omega
  intro hm
  by_cases one : m % 3 = 1
  · exact ⟨m, by omega, by simp [term, one]⟩
  by_cases two : m % 3 = 2
  · exact ⟨m + 1, by omega, by unfold term; split_ifs <;> omega⟩
  exact ⟨3 * (m / 6) + 2, by omega, by rw [(formula _).2.1]; omega⟩

end AlternatingGreedy
