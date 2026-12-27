import Growth.Discount
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.PSeries

/-!
# The deterministic part of the edge clock

After i births the two initial vertices and their descendants have
aggregate rate `2a + α i`. Drop the first holding time for the upper
comparison, or shift the denominators by two for a lower comparison.
-/

noncomputable section
open Finset Real Filter
open scoped Topology

namespace PA.BirthRate
variable (f : BirthRate)

def edgeRate (i : ℕ) : ℝ := 2*f.a + f.alpha * i

theorem edgeRate_pos (i : ℕ) : 0 < f.edgeRate i := by
  have := f.first
  have := f.alpha_pos
  unfold edgeRate
  positivity

/-- Mean time of the first m births, hence of reaching size m+2. -/
def meanTime (m : ℕ) : ℝ := ∑ i ∈ range m, (f.edgeRate i)⁻¹

theorem meanTime_lower (m : ℕ) :
    ((harmonic (m+1) : ℝ) - 1) / f.alpha ≤ f.meanTime m := by
  have hα := f.alpha_pos
  have step (i : ℕ) : ((i:ℝ)+2)⁻¹ / f.alpha ≤ (f.edgeRate i)⁻¹ := by
    rw [div_eq_mul_inv, ← mul_inv]
    exact inv_anti₀ (f.edgeRate_pos i) (by unfold edgeRate alpha; nlinarith [f.slope])
  induction m with
  | zero => simp [meanTime, harmonic]
  | succ m ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    rw [show f.meanTime (m+1) = f.meanTime m + (f.edgeRate m)⁻¹ by
      simp only [meanTime, sum_range_succ]]
    push_cast
    rw [show (m:ℝ) + 1 + 1 = m+2 by ring]
    rw [sub_div, add_div]
    rw [sub_div] at ih
    linarith only [ih, step m]

theorem meanTime_upper (m : ℕ) :
    f.meanTime (m+1) ≤ (2*f.a)⁻¹ + (harmonic m : ℝ) / f.alpha := by
  have hα := f.alpha_pos
  induction m with
  | zero => simp [meanTime, harmonic, edgeRate]
  | succ m ih =>
    have le : f.alpha * ((m:ℝ)+1) ≤ f.edgeRate (m+1) := by
      simp only [edgeRate, Nat.cast_succ]
      linarith only [f.first]
    have step : (f.edgeRate (m+1))⁻¹ ≤ ((m:ℝ)+1)⁻¹ / f.alpha := by
      rw [div_eq_mul_inv, ← mul_inv, mul_comm _ f.alpha]
      exact inv_anti₀ (by positivity) le
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
    rw [show f.meanTime (m+1+1) = f.meanTime (m+1) + (f.edgeRate (m+1))⁻¹ by
      simp only [meanTime, sum_range_succ]]
    push_cast
    rw [add_div, ← add_assoc]
    exact add_le_add ih step

/-- A single additive constant that works at every size. -/
def bias : ℝ := (2*f.a)⁻¹ + 1/f.alpha

theorem bias_pos : 0 < f.bias := by
  have := f.first
  have := f.alpha_pos
  unfold bias
  positivity

theorem time_close (m : ℕ) :
    |f.meanTime (m+1) - log ((m+3:ℕ) : ℝ) / f.alpha| ≤ f.bias := by
  have hα := f.alpha_pos
  have ha : 0 < (2*f.a)⁻¹ := inv_pos.mpr (mul_pos (by norm_num) f.first)
  apply abs_le.mpr
  constructor
  · have h := div_le_div_of_nonneg_right (log_add_one_le_harmonic (m+2)) hα.le
    unfold bias
    have z := f.meanTime_lower (m+1)
    rw [sub_div] at z
    linarith only [ha, z, h]
  · have h : (harmonic m : ℝ) ≤ 1 + log ((m+3:ℕ) : ℝ) := by
      rcases eq_or_ne m 0 with rfl | hm
      · exact (harmonic_le_one_add_log 0).trans (by
          have h0 := log_nonneg (show (1:ℝ) ≤ ((0+3:ℕ):ℝ) by norm_num)
          simpa using h0)
      · refine (harmonic_le_one_add_log m).trans (add_le_add_right ?_ _)
        exact log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm))
          (by exact_mod_cast (show m ≤ m+3 by omega))
    unfold bias
    have z := div_le_div_of_nonneg_right h hα.le
    rw [add_div] at z
    linarith only [f.meanTime_upper m, z]

/-- The variances of the individual waiting times have a summable
majorant, since their rates grow at least linearly. -/
theorem finite_variance :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, ∑ i ∈ range m, 1 / (f.edgeRate i)^2 ≤ C := by
  have hα := f.alpha_pos
  have h : Summable (fun i : ℕ => 1 / (f.edgeRate i)^2) := by
    have series := (Real.summable_nat_rpow.mpr (show -(2:ℝ) < -1 by norm_num)).mul_left
      (1/f.alpha^2)
    apply Summable.of_norm_bounded_eventually_nat series
    filter_upwards [eventually_ge_atTop 1] with i hi
    have he := f.edgeRate_pos i
    have hle : f.alpha * i ≤ f.edgeRate i := le_add_of_nonneg_left (by linarith [f.first])
    rw [Real.norm_of_nonneg (by positivity), rpow_neg (by positivity), rpow_two,
      ← one_div, div_mul_div_comm, one_mul, ← mul_pow]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) hle 2)
  exact ⟨_, tsum_nonneg (fun i => by positivity),
    fun m => h.sum_le_tsum _ fun i _ => by positivity⟩

end PA.BirthRate
