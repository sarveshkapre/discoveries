import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination

namespace CircleGeneralCertificate

/-- The columns are the seventeen nonempty participant orbits in mask order
1,3,5,7,9,11,15,19,21,23,27,31,43,47,55,63,127 and the secret entropy. -/
theorem ratioArithmetic (h : Fin 18 → ℝ)
    (mono : h 15 ≤ h 16)
    (s1 : h 1 ≤ 2 * h 0)
    (s2 : h 0 + h 5 ≤ h 2 + h 4)
    (s3 : h 1 + h 6 ≤ h 3 + h 5)
    (s4 : h 2 + h 9 ≤ h 5 + h 8)
    (s5 : h 8 + h 13 ≤ 2 * h 12)
    (s6 : h 0 + h 3 ≤ 2 * h 1)
    (s7 : h 0 + h 8 ≤ h 2 + h 4)
    (s8 : h 5 + h 11 ≤ h 6 + h 10)
    (s9 : h 6 + h 15 + h 17 ≤ 2 * h 11)
    (s10 : h 13 + h 16 + h 17 ≤ 2 * h 15)
    (s11 : h 4 ≤ 2 * h 0)
    (s12 : h 5 + h 11 ≤ h 6 + h 9)
    (s13 : h 14 + h 16 + h 17 ≤ 2 * h 15)
    (copies : 6 * h 9 + 9 * h 10 + 4 * h 12 + 19 * h 15 + 3 * h 17 ≤
        3 * h 11 + 10 * h 13 + 25 * h 14) :
    50 * h 17 ≤ 33 * h 0 := by
  linear_combination 33 * mono + 17 * s1 + 2 * s2 + 17 * s3 + 16 * s4 +
    2 * s5 + 17 * s6 + 14 * s7 + 9 * s8 + 14 * s9 + 8 * s10 +
    16 * s11 + 22 * s12 + 25 * s13 + copies

#print axioms ratioArithmetic

end CircleGeneralCertificate
