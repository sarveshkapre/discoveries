import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Consecutive differences of the least cosine cutoff

Clark Kimberling's A248359. A quartic lower bound on the cosine
deficit confines the least admissible integer to a short interval.
-/

open Real

namespace CosineCutoff

noncomputable def slope := π ^ 2 / 2

def admissible (n k : ℕ) : Prop :=
  0 < k ∧ 1 < cos (π / (k : ℝ)) + 1 / ((k : ℝ) * n)

private theorem constants :
    4.92 < slope ∧ slope < 4.935 ∧ π ^ 4 / 24 < 4.1 := by
  have lo := pi_gt_d4
  have hi := pi_lt_d4
  have up := pow_le_pow_left₀ pi_pos.le hi.le 4
  unfold slope
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · nlinarith [pi_pos]
  · linarith

private theorem quartic {x : ℝ} (hx : 0 < x) :
    x ^ 2 / 2 - x ^ 4 / 24 ≤ 1 - cos x := by
  have hs := mul_le_mul_of_nonneg_left
    (sin_gt_sub_cube (show 0 < x / 2 by positivity)).le hx.le
  have hh := sin_sq_eq_half_sub (x / 2)
  rw [show 2 * (x / 2) = x by ring] at hh
  nlinarith [sq_nonneg (sin (x / 2) - x / 2)]

private theorem sufficient {n k : ℕ} (hn : 0 < n) (h : slope * n < k) :
    admissible n k := by
  have hk : 0 < (k : ℝ) := lt_trans (by unfold slope; positivity) h
  have hn' : 0 < (n : ℝ) := by positivity
  refine ⟨by exact_mod_cast hk, ?_⟩
  have ht : (π / (k : ℝ)) ^ 2 / 2 < 1 / ((k : ℝ) * n) := by
    unfold slope at h
    field_simp
    linarith
  linarith [one_sub_sq_div_two_le_cos (x := π / (k : ℝ))]

private theorem necessary {n k : ℕ} (hn : 0 < n) (h : admissible n k) :
    slope * n - 1 / (3 * n) < (k : ℝ) := by
  obtain ⟨hk, h⟩ := h
  have hk' : 0 < (k : ℝ) := by positivity
  have hn' : 0 < (n : ℝ) := by positivity
  have coarse : 2 * n < k := by
    have aux : |π / (k : ℝ)| ≤ π := by
      rw [abs_of_pos (by positivity)]
      exact div_le_self pi_pos.le (by exact_mod_cast hk)
    have hc := cos_le_one_sub_mul_cos_sq aux
    have e : 2 / π ^ 2 * (π / (k : ℝ)) ^ 2 < 1 / ((k : ℝ) * n) := by linarith
    have := pi_pos
    field_simp at e
    exact_mod_cast e
  have h3 : 3 ≤ (k : ℝ) := by exact_mod_cast (show 3 ≤ k by omega)
  have q := quartic (show 0 < π / (k : ℝ) by positivity)
  have aux : (π / (k : ℝ)) ^ 2 / 2 - (π / (k : ℝ)) ^ 4 / 24 < 1 / ((k : ℝ) * n) :=
    by linarith
  have main : (slope * n - (k : ℝ)) * (k : ℝ) ^ 2 < π ^ 4 / 24 * n := by
    unfold slope
    field_simp at aux
    linarith
  obtain ⟨low, _, upper⟩ := constants
  have h4 : 4 * (n : ℝ) < k := by
    by_contra! hneg
    have he : 0.92 * (n : ℝ) ≤ slope * n - k := by nlinarith
    have hk2 : 9 ≤ (k : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul he hk2 (by norm_num) (le_trans (by positivity) he),
      mul_lt_mul_of_pos_right upper hn']
  by_contra! hneg
  have he : 1 / (3 * (n : ℝ)) ≤ slope * n - k := by linarith
  have hk2 : (4 * (n : ℝ)) ^ 2 ≤ (k : ℝ) ^ 2 := by nlinarith
  have b := mul_le_mul he hk2 (sq_nonneg _) (le_trans (by positivity) he)
  have eq : 1 / (3 * (n : ℝ)) * (4 * (n : ℝ)) ^ 2 = 16 / 3 * n := by
    field_simp
    norm_num
  rw [eq] at b
  linarith [mul_lt_mul_of_pos_right upper hn']

/-- A certificate for the least positive k satisfying the strict inequality. -/
def Cut (n k : ℕ) : Prop := admissible n k ∧ ∀ j, admissible n j → k ≤ j

theorem exists_cut (n : ℕ) (hn : 0 < n) : ∃ k, Cut n k := by
  classical
  have h : ∃ k, admissible n k := by
    obtain ⟨k, hk⟩ := exists_nat_gt (slope * n)
    exact ⟨k, sufficient hn hk⟩
  exact ⟨Nat.find h, Nat.find_spec h, fun _ hj => Nat.find_min' h hj⟩

/-- The left error shrinks inversely with n. No monotonicity assumption
on the original cosine test is needed. -/
theorem interval {n k : ℕ} (hn : 0 < n) (h : Cut n k) :
    slope * n - 1 / (3 * n) < (k : ℝ) ∧ (k : ℝ) ≤ slope * n + 1 := by
  refine ⟨necessary hn h.1, ?_⟩
  have hk := h.1.1
  by_contra! hbig
  have hh : slope * n < ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hk, Nat.cast_one]
    linarith
  have := h.2 _ (sufficient hn hh)
  omega

private theorem plus_five {n k : ℕ} (hn : 0 < n) (h : Cut n k) :
    admissible (n + 1) (k + 5) := by
  apply sufficient (by omega)
  push_cast
  obtain ⟨low, up, _⟩ := constants
  have hh := (interval hn h).1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  by_cases hs : 6 ≤ (n : ℝ)
  · have he : 1 / (3 * (n : ℝ)) ≤ 1 / 18 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have he : 1 / (3 * (n : ℝ)) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hl : 5 * (n : ℝ) < k + 1 := by
    linarith [mul_lt_mul_of_pos_right low (show 0 < (n : ℝ) by positivity)]
  have hu : 5 * n ≤ k := by
    have hs' : 5 * n < k + 1 := by exact_mod_cast hl
    omega
  have hu' : 5 * (n : ℝ) ≤ k := by exact_mod_cast hu
  nlinarith

/-- Consecutive least admissible positive integers differ by four or five. -/
theorem jumps {n k l : ℕ} (hn : 0 < n) (h : Cut n k) (g : Cut (n + 1) l) :
    l = k + 4 ∨ l = k + 5 := by
  have up := g.2 _ (plus_five hn h)
  have hk := (interval hn h).2
  have hl := (interval (by omega) g).1
  push_cast at hl
  have hsmall : 1 / (3 * ((n : ℝ) + 1)) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h3 : k + 3 < l := by
    have : (k : ℝ) + 3 < l := by linarith [constants.1]
    exact_mod_cast this
  omega

end CosineCutoff
