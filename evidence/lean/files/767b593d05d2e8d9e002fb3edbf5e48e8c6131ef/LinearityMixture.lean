import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Arithmetic of the improved strong linear MIP bound. The protocol
proof supplies the disagreement probabilities using the AHRS test. -/

namespace LinearityMixture

private def indicator (b : Bool) : Int := if b then 1 else 0

theorem exactlyOne (a b c : Bool) :
    indicator a + indicator b + indicator c -
      2 * (indicator a * indicator b + indicator a * indicator c + indicator b * indicator c) ≤
    indicator ((a && !b && !c) || (!a && b && !c) || (!a && !b && c)) := by
  cases a <;> cases b <;> cases c <;> decide

theorem oneErrorLowerBound (a b c d : ℝ)
    (h : a + b + c - 2 * (a*b + a*c + b*c) ≤ d) :
    a + b + c - (2/3 : ℝ) * (a + b + c)^2 ≤ d := by
  nlinarith [sq_nonneg (a-b), sq_nonneg (a-c), sq_nonneg (b-c)]

theorem errorCharge (s d : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 2/3)
    (hd : d ≤ 2/9) (h : s - (2/3 : ℝ)*s^2 ≤ d) : (9/11 : ℝ)*s ≤ d := by
  have small : s ≤ 3/11 := by
    by_contra! above
    have left : 0 ≤ s - 3/11 := by linarith
    have right : 0 ≤ 1 - (2/3 : ℝ)*(s+3/11) := by linarith
    have prod := mul_nonneg left right
    nlinarith only [prod, h, hd]
  nlinarith only [mul_nonneg hs (sub_nonneg.mpr small), h]

theorem mixedAcceptance (κ β d s p : ℝ)
    (hk : κ ≤ 59/81)
    (hb : β * (11 - 9*κ) = 2)
    (hp : p ≤ 1) (hs : 0 ≤ s)
    (hnear : d < 2/9 → p ≤ κ + s ∧ (9/11 : ℝ)*s ≤ d) :
    β*p + (1-β)*(1-d) ≤ 7/9 + (2/9 : ℝ)*β := by
  have denom : 0 < 11 - 9*κ := by linarith
  have hb0 : 0 ≤ β := by
    by_contra! h
    have neg := mul_neg_of_neg_of_pos h denom
    linarith
  have hb1 : β ≤ 9/20 := by
    by_contra! h
    have gt := mul_lt_mul_of_pos_right h denom
    nlinarith only [gt, hk, hb]
  have align : 1 - β*(1-κ) = 7/9 + (2/9 : ℝ)*β := by nlinarith only [hb]
  by_cases near : d < 2/9
  · obtain ⟨close, charge⟩ := hnear near
    have a := mul_le_mul_of_nonneg_left close hb0
    have b := mul_le_mul_of_nonneg_left charge (show 0 ≤ 1-β by linarith)
    have c := mul_nonneg hs (show 0 ≤ (9/11 : ℝ)*(1-β)-β by linarith)
    nlinarith only [align, a, b, c]
  · have a := mul_le_mul_of_nonneg_left hp hb0
    have b := mul_nonneg (show 0 ≤ 1-β by linarith) (show 0 ≤ d - 2/9 by linarith)
    nlinarith only [a, b]

theorem ternaryBlock : (7/9 : ℚ) + (2/9)*(2/(11-9*(2/3))) = 13/15 := by norm_num

theorem fiveTernaryBlocks : (13/15 : ℚ)^5 < 1/2 ∧ 3^15 ≤ (2 : ℕ)^24 := by norm_num

end LinearityMixture
