import Mathlib.Algebra.Order.Field.Rat
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases

/-!
# The strict-ratio sequence S(4,8) (OEIS A019479)

The determinant of two adjacent columns measures the slack in the ratio
inequality. Its error under the proposed affine recurrence is controlled
by a third-order recurrence with small coefficients.
-/

namespace StrictPisot

/-- Richard Guy's definition with the minimum over all integers. -/
def Follows (a : ℕ → ℤ) : Prop :=
  a 0 = 4 ∧ a 1 = 8 ∧ ∀ n : ℕ, IsLeast
    {t : ℤ | (a (n + 1) : ℚ) / a n < (t : ℚ) / a (n + 1)} (a (n + 2))

/-- Candidate sequence for the linear recurrence. -/
def v : ℕ → ℤ
  | 0 => 4
  | 1 => 8
  | 2 => 17
  | n + 3 => 2 * v (n + 2) + v n - 1

private def det (n : ℕ) : ℤ := v n * v (n + 2) - v (n + 1) ^ 2

private def err (n : ℕ) : ℤ := det (n + 3) - 2 * det (n + 2) - det n

private lemma err_step (n : ℕ) : err (n + 3) = err n - 2 * err (n + 1) := by
  simp only [err, det, v, Nat.add_assoc]
  ring

private def InBounds (n : ℕ) : Prop :=
  -(2 : ℤ) ^ n ≤ err n ∧ err n < 2 ^ n ∧
  (2 : ℤ) ^ n ≤ det n ∧ (2 : ℤ) ^ n ≤ v n - det n

private instance (n : ℕ) : Decidable (InBounds n) := by
  unfold InBounds
  infer_instance

private lemma propagate (n : ℕ) (h₀ : InBounds n) (h₁ : InBounds (n + 1))
    (h₂ : InBounds (n + 2)) : InBounds (n + 3) := by
  have hp : (0 : ℤ) < 2 ^ n := by positivity
  have hd : det (n + 3) = 2 * det (n + 2) + det n + err n := by unfold err; ring
  unfold InBounds at *
  rw [err_step, hd, v]
  simp only [pow_succ] at h₁ h₂ ⊢
  omega

private lemma large (n : ℕ) : InBounds (n + 7) ∧ InBounds (n + 8) ∧ InBounds (n + 9) := by
  induction n with
  | zero => decide +kernel
  | succ n ih => exact ⟨ih.2.1, ih.2.2, propagate (n + 7) ih.1 ih.2.1 ih.2.2⟩

/-- The first endpoint is strict and the second is attained at n = 0. -/
theorem slack (n : ℕ) :
    0 < v n * v (n + 2) - v (n + 1) ^ 2 ∧ v n * v (n + 2) - v (n + 1) ^ 2 ≤ v n := by
  change 0 < det n ∧ det n ≤ v n
  by_cases h : n < 7
  · exact (show ∀ i : Fin 7, 0 < det i ∧ det i ≤ v i by decide +kernel) ⟨n, h⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 7 ≤ n by omega)
    rw [Nat.add_comm]
    have hb := (large m).1.2.2
    have hp : (0 : ℤ) < 2 ^ (m + 7) := by positivity
    omega

private lemma pos (n : ℕ) : 0 < v n := lt_of_lt_of_le (slack n).1 (slack n).2

private lemma ratio (n : ℕ) (t : ℤ) :
    (v (n + 1) : ℚ) / v n < (t : ℚ) / v (n + 1) ↔ v (n + 1) ^ 2 < v n * t := by
  have h (i : ℕ) : (0 : ℚ) < v i := by exact_mod_cast pos i
  rw [div_lt_div_iff₀ (h n) (h (n + 1)), ← sq, mul_comm (t : ℚ)]
  norm_cast

theorem follows : Follows v := by
  refine ⟨rfl, rfl, fun n => ⟨(ratio n _).mpr ?_, ?_⟩⟩
  · exact sub_pos.mp (slack n).1
  · intro t ht
    have hs := (ratio n t).mp ht
    by_contra! hn
    have hb := mul_le_mul_of_nonneg_left (show t ≤ v (n + 2) - 1 by omega) (pos n).le
    rw [mul_sub, mul_one] at hb
    have := (slack n).2
    omega

theorem unique {a : ℕ → ℤ} (ha : Follows a) : a = v := by
  funext n
  induction n using Nat.twoStepInduction with
  | zero => exact ha.1
  | one => exact ha.2.1
  | more n h₀ h₁ =>
    have ht := ha.2.2 n
    rw [h₀, h₁] at ht
    exact ht.unique (follows.2.2 n)

/-- The proposed fourth-order recurrence holds from its first possible index. -/
theorem recurrence {a : ℕ → ℤ} (ha : Follows a) (n : ℕ) :
    a (n + 4) = 3 * a (n + 3) - 2 * a (n + 2) + a (n + 1) - a n := by
  rw [unique ha]
  simp only [v]
  ring

open PowerSeries

/-- Colin Barker's ordinary generating function, with the denominator cleared. -/
theorem series {a : ℕ → ℤ} (ha : Follows a) :
    PowerSeries.mk a * (1 - C 3 * X ^ 1 + C 2 * X ^ 2 - X ^ 3 + X ^ 4) =
      C 4 - C 4 * X ^ 1 + X ^ 2 - C 2 * X ^ 3 := by
  ext n
  have shift (c : ℤ) (k : ℕ) :
      PowerSeries.mk a * (C c * X ^ k) = C c * (PowerSeries.mk a * X ^ k) := mul_left_comm ..
  simp only [mul_add, mul_sub, mul_one, shift, map_add, map_sub, coeff_C_mul,
    coeff_mul_X_pow', coeff_C, coeff_X_pow, coeff_mk]
  by_cases h : n < 4
  · rw [unique ha]
    interval_cases n <;> norm_num [v]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ n by omega)
    rw [Nat.add_comm]
    simp (disch := omega) only [if_neg, if_pos, show m + 4 - 1 = m + 3 by omega,
      show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega,
      Nat.add_sub_cancel]
    have := recurrence ha m
    omega

end StrictPisot
