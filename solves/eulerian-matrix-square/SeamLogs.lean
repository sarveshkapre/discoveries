import Mathlib

/-! Logarithm and window bounds at n=352, all from rational inequalities. -/
namespace SeamLogs
open Real Finset

theorem ratio8 : 0.1177 < log (9/8) ∧ log (9/8) < 0.118 := by
  have a := Real.sum_range_le_log_div (x:=1/17) (by norm_num) (by norm_num) 2
  have b := Real.log_div_le_sum_range_add (x:=1/17) (by norm_num) (by norm_num) 2
  norm_num [sum_range_succ] at a b ⊢
  constructor <;> linarith

theorem ratio9 : 0.1053 < log (10/9) ∧ log (10/9) < 0.1054 := by
  have a := Real.sum_range_le_log_div (x:=1/19) (by norm_num) (by norm_num) 2
  have b := Real.log_div_le_sum_range_add (x:=1/19) (by norm_num) (by norm_num) 2
  norm_num [sum_range_succ] at a b ⊢
  constructor <;> linarith

theorem sizes : 2 < log 9 ∧ log 10 < 2.31 := by
  have a := Real.log_div (show (9:ℝ) ≠ 0 by norm_num) (show (8:ℝ) ≠ 0 by norm_num)
  have b := Real.log_div (show (10:ℝ) ≠ 0 by norm_num) (show (9:ℝ) ≠ 0 by norm_num)
  have c : log 8 = 3 * log 2 := by
    have e := Real.log_pow (2:ℝ) 3
    norm_num at e
    exact e
  obtain ⟨p,q⟩ := ratio8
  constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9, ratio9.2]

theorem window : 36.5 < 1.95 * √352 ∧ 2 * √352 < 37.6 ∧
    39 < √(0.85 * 352 * log 352) := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 352 by norm_num)
  have z := Real.sqrt_nonneg 352
  have e := Real.log_pow (2:ℝ) 8
  norm_num at e
  have l := Real.log_le_log (show (0:ℝ) < 256 by norm_num) (by norm_num : (256:ℝ) ≤ 352)
  have t : 5.5 < log 352 := by linarith [Real.log_two_gt_d9]
  refine ⟨?_,?_,?_⟩
  · nlinarith
  · nlinarith
  · have := Real.sq_sqrt (show (0:ℝ) ≤ 0.85*352*log 352 by linarith)
    nlinarith [Real.sqrt_nonneg (0.85*352*log 352)]

#print axioms ratio8
#print axioms ratio9
#print axioms sizes
#print axioms window
end SeamLogs
