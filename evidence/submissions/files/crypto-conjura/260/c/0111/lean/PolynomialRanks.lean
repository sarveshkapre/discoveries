import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The support-to-rank transfer, after taking logarithms of support sizes. -/

namespace CirclePolynomialRanks

/-- If recovery leaves the support size unchanged, it leaves the rank unchanged. -/
theorem recovery {a b : ℕ} {logQ lowerError upperError logSupport : ℝ}
    (gap : lowerError + upperError < logQ) (scale : 0 ≤ logQ)
    (rankMono : a ≤ b)
    (shareUpper : logSupport ≤ a * logQ + upperError)
    (jointLower : b * logQ - lowerError ≤ logSupport) : a = b := by
  by_contra unequal
  have nextRank : (a : ℝ) + 1 ≤ b := by
    exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne rankMono unequal)
  have scaled := mul_le_mul_of_nonneg_right nextRank scale
  nlinarith only [gap, scaled, shareUpper, jointLower]

/-- A product support forces the secret to contribute all its rank. -/
theorem privacy {a b k : ℕ} {logQ lowerError upperError logSupport : ℝ}
    (gap : lowerError + upperError < logQ) (scale : 0 ≤ logQ)
    (rankUpper : b ≤ a + k)
    (shareLower : a * logQ - lowerError ≤ logSupport)
    (jointUpper : logSupport + k * logQ ≤ b * logQ + upperError) : b = a + k := by
  by_contra unequal
  have nextRank : (b : ℝ) + 1 ≤ (a : ℝ) + k := by
    exact_mod_cast Nat.succ_le_of_lt (lt_of_le_of_ne rankUpper unequal)
  have scaled := mul_le_mul_of_nonneg_right nextRank scale
  nlinarith only [gap, scaled, shareLower, jointUpper]

/-- The circle rank lower bound transfers to the actual share alphabet. -/
theorem circleAlphabet {rank secretRank logQ lowerError logAlphabet : ℝ}
    (scale : 0 ≤ logQ) (circleRank : 8 * secretRank ≤ 5 * rank)
    (support : rank * logQ - lowerError ≤ logAlphabet) :
    8 * secretRank * logQ ≤ 5 * logAlphabet + 5 * lowerError := by
  have scaled := mul_le_mul_of_nonneg_right circleRank scale
  nlinarith only [scaled, support]

end CirclePolynomialRanks
