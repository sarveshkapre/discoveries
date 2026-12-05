import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CircleGap

open Finset

/-- The likelihood ratios are indexed by the support of the joint distribution. -/
theorem logLikelihoodBound {ι : Type*} (support : Finset ι) (weight ratio : ι → ℝ)
    (nonnegative : ∀ i ∈ support, 0 ≤ weight i)
    (mass : ∑ i ∈ support, weight i = 1)
    (positive : ∀ i ∈ support, 0 < ratio i) :
    (∑ i ∈ support, weight i * Real.log (ratio i)) ≤
      Real.log (∑ i ∈ support, weight i * ratio i) := by
  have concave : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) Real.log :=
    strictConcaveOn_log_Ioi.concaveOn
  simpa only [smul_eq_mul] using concave.le_map_sum nonnegative mass positive

/-- The mean logarithmic squared Frobenius norm bounds both residual terms. -/
theorem conditionalMatrixTradeoff (secret share localInfo meanLogNorm : ℝ)
    (circle : 50 * secret ≤ 33 * share)
    (stability : 14 * secret ≤ 231 * localInfo + 5 * (33 * share - 50 * secret))
    (matrixBound : localInfo ≤ 2 * meanLogNorm) :
    max (50 * secret / 33) (8 * secret / 5 - 14 * meanLogNorm / 5) ≤ share := by
  apply max_le
  · linarith
  · linarith

theorem halfwayBound (secret share localInfo meanLogNorm : ℝ)
    (circle : 50 * secret ≤ 33 * share)
    (stability : 14 * secret ≤ 231 * localInfo + 5 * (33 * share - 50 * secret))
    (matrixBound : localInfo ≤ 2 * meanLogNorm) (rankBudget : 66 * meanLogNorm ≤ secret) :
    257 * secret ≤ 165 * share := by
  have bound := le_trans (le_max_right _ _)
    (conditionalMatrixTradeoff secret share localInfo meanLogNorm circle stability matrixBound)
  linarith

/-- Use a sample-count certificate with the two residual information terms. -/
theorem variableSampleRankBound (m secret share localInfo meanLogNorm : ℝ) (hm : 4 ≤ m)
    (certificate : 2 * (5 * m - 4) * secret ≤
      2 * (3 * m - 2) * share + (m * (2 * m - 1)) * localInfo)
    (matrixBound : localInfo ≤ 2 * meanLogNorm) :
    (5 * m - 4) * secret ≤ (3 * m - 2) * share + (m * (2 * m - 1)) * meanLogNorm := by
  have coefficient : 0 ≤ m * (2 * m - 1) :=
    mul_nonneg (by linarith) (by linarith)
  have scaled := mul_le_mul_of_nonneg_left matrixBound coefficient
  linarith

/-- Seven draws give the stated numerical instance of the rank bound. -/
theorem sevenSampleRankBound (secret share localInfo meanLogNorm : ℝ)
    (certificate : 62 * secret ≤ 38 * share + 91 * localInfo)
    (matrixBound : localInfo ≤ 2 * meanLogNorm) (rankBudget : 132 * meanLogNorm ≤ secret) :
    4001 * secret ≤ 2508 * share := by
  linarith

#print axioms logLikelihoodBound
#print axioms conditionalMatrixTradeoff
#print axioms halfwayBound
#print axioms variableSampleRankBound
#print axioms sevenSampleRankBound

end CircleGap
