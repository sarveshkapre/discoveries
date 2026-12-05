import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace CircleResidualDependence

def eOne (h : Fin 18 → ℝ) : ℝ :=
  -h 10 + h 11 - h 12 + h 13 + 2 * h 14 - 2 * h 15 - h 17

def eTwo (h : Fin 18 → ℝ) : ℝ :=
  -h 9 - h 10 + h 13 + 3 * h 14 - 2 * h 15

/-- The Shannon rows are expressed in the averaged entropy coordinates.
The mask expansion is checked separately by verify.py. -/
theorem circle_arithmetic (h : Fin 18 → ℝ) (p error : ℝ)
    (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2)
    (mono : h 15 ≤ h 16)
    (s1 : h 8 + h 13 ≤ 2 * h 12)
    (s2 : h 2 + h 9 ≤ h 5 + h 8)
    (s3 : h 4 + h 9 ≤ h 7 + h 8)
    (s4 : h 0 + h 5 ≤ h 2 + h 4)
    (s5 : h 3 + h 11 ≤ h 6 + h 9)
    (s6 : h 7 + h 11 ≤ h 9 + h 10)
    (s7 : h 13 + h 16 + h 17 ≤ 2 * h 15)
    (s8 : h 6 + h 15 + h 17 ≤ 2 * h 11)
    (s9 : h 2 + h 6 ≤ h 3 + h 5)
    (s10 : h 2 ≤ 2 * h 0)
    (s11 : h 5 + h 11 ≤ h 6 + h 10)
    (s12 : h 14 + h 16 + h 17 ≤ 2 * h 15)
    (s13 : h 0 + h 8 ≤ 2 * h 2)
    (s14 : h 4 ≤ 2 * h 0)
    (s15 : h 5 + h 11 ≤ h 6 + h 9)
    (aux : 0 ≤ (2 - p) * eOne h + (p - 1) * eTwo h + error) :
    8 * (p + 1) * h 17 ≤ (6 * p + 4) * h 0 + 4 * error := by
  have one : 0 ≤ 10 * h 0 - 16 * h 17 - 4 * eOne h := by
    unfold eOne
    linear_combination 10 * mono + 2 * s1 + 4 * s2 + 2 * s3 + 6 * s4 +
      4 * s5 + 2 * s6 + 2 * s7 + 2 * s8 + 4 * s9 + 6 * s10 + 2 * s11 +
      8 * s12 + 4 * s13 + 4 * s14
  have two : 0 ≤ 16 * h 0 - 24 * h 17 - 4 * eTwo h := by
    unfold eTwo
    linear_combination 16 * mono + 8 * s2 + 8 * s4 + 8 * s5 + 4 * s7 +
      8 * s8 + 8 * s9 + 8 * s10 + 4 * s11 + 12 * s12 + 8 * s13 +
      8 * s14 + 4 * s15
  have mix := add_nonneg (mul_nonneg (sub_nonneg.mpr hp₂) one)
    (mul_nonneg (sub_nonneg.mpr hp₁) two)
  linear_combination mix + 4 * aux

/-- A common coordinate adds precisely (2-p) times its leakage to the
inequality for the two marginals after conditioning on that coordinate. -/
theorem leakage_arithmetic {p error marginal₁ marginal₂ joint shared bound : ℝ}
    (hp : p ≤ 2) (common : shared ≤ bound)
    (residual : marginal₁ + marginal₂ - 2 * shared ≤ p * (joint - shared) + error) :
    marginal₁ + marginal₂ ≤ p * joint + (2 - p) * bound + error := by
  have term := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr common)
  linear_combination residual + term

#print axioms circle_arithmetic
#print axioms leakage_arithmetic

end CircleResidualDependence
