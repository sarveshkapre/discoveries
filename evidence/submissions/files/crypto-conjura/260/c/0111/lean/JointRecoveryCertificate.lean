import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination

namespace CircleJointRecovery

/-- Arithmetic of the copy estimate. The two q bounds are the increases
in conditional mutual information after observing W and (W,S'). -/
theorem copy_arithmetic {f conditioned q qW qU r u v p₁ p₂ p₃ : ℝ}
    (copy : conditioned ≤ 3 * r + qW)
    (change : f ≤ conditioned + qU - q + p₁ + p₂ + p₃)
    (p1 : p₁ ≤ v) (p2 : p₂ ≤ u + v) (p3 : p₃ ≤ u + v)
    (first : qW - q ≤ u) (second : qU - q ≤ u + v) :
    f ≤ q + 3 * r + 4 * u + 4 * v := by
  linear_combination change + copy + p1 + p2 + p3 + first + second

/-- The reduced entropy coefficients for the joint recovery view.
The integer mask expansion is independently checked by verify.py. -/
theorem circle_arithmetic (h : Fin 18 → ℝ) (penalty : ℝ)
    (mono : h 15 ≤ h 16)
    (s1 : h 1 + h 6 ≤ h 3 + h 5)
    (s2 : h 8 + h 13 ≤ 2 * h 12)
    (s3 : h 4 + h 9 ≤ h 7 + h 8)
    (s4 : h 0 + h 3 ≤ h 1 + h 2)
    (s5 : h 0 + h 5 ≤ h 2 + h 4)
    (s6 : h 7 + h 11 ≤ h 9 + h 10)
    (s7 : h 13 + h 16 + h 17 ≤ 2 * h 15)
    (s8 : h 2 ≤ 2 * h 0)
    (s9 : h 5 + h 11 ≤ h 6 + h 10)
    (s10 : h 14 + h 16 + h 17 ≤ 2 * h 15)
    (s11 : h 1 + h 9 ≤ h 3 + h 5)
    (s12 : h 5 + h 11 ≤ h 6 + h 9)
    (four : 6 * h 9 + 9 * h 10 + 4 * h 12 + 19 * h 15 + 3 * h 17 ≤
      3 * h 11 + 10 * h 13 + 25 * h 14)
    (joint : h 6 + h 10 + h 12 + 3 * h 15 + 2 * h 17 ≤
      3 * h 11 + h 13 + 2 * h 14 + penalty) :
    162 * h 17 ≤ 103 * h 0 + 28 * penalty := by
  linear_combination 103 * mono + 43 * s1 + 16 * s2 + 16 * s3 + 87 * s4 +
    16 * s5 + 16 * s6 + 22 * s7 + 103 * s8 + 21 * s9 + 81 * s10 +
    44 * s11 + 50 * s12 + four + 28 * joint

#print axioms copy_arithmetic
#print axioms circle_arithmetic

end CircleJointRecovery
