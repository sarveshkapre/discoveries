import Mathlib

/-!
# A finite-tail bound for a fixed pair-sector base in Erdős Problem #307

This file isolates the algebraic identity behind the exact enumeration of the
canonical two-tail family.  It is independent of the all-odd certificate.
-/

namespace Erdos307PairSector

/-- If a 58-prime base has maximum `m`, its other 57 reciprocals are bounded
by `T₅₇`, and two larger tails can lift the total mass above two, then `m` is
bounded by `3 / (2-T₅₇)`. -/
theorem base_max_bound (m T₅₇ Tbase : ℝ)
    (maximumPositive : 0 < m)
    (gapPositive : 0 < 2 - T₅₇)
    (baseMassUpper : Tbase ≤ T₅₇ + 1 / m)
    (twoTailsCanCross : 2 < Tbase + 2 / m) :
    m < 3 / (2 - T₅₇) := by
  have combined : 2 < T₅₇ + 3 / m := by
    calc
      2 < Tbase + 2 / m := twoTailsCanCross
      _ ≤ (T₅₇ + 1 / m) + 2 / m := by gcongr
      _ = T₅₇ + 3 / m := by ring
  apply (lt_div_iff₀ gapPositive).2
  have := (lt_div_iff₀ maximumPositive).mp (show 2 - T₅₇ < 3 / m by linarith)
  nlinarith

/-- If a positive reciprocal deficit is crossed by two ordered positive
tails, then the smaller tail is below twice the reciprocal-deficit
threshold.  This is the analytic step used to obtain `q ≤ 1583`. -/
theorem smaller_tail_reciprocal_bound (gap p q : ℝ)
    (gapPositive : 0 < gap)
    (qPositive : 0 < q)
    (tailsOrdered : q < p)
    (twoTailsCross : gap < 1 / q + 1 / p) :
    q < 2 / gap := by
  have reciprocalOrder : 1 / p < 1 / q := one_div_lt_one_div_of_lt qPositive tailsOrdered
  have gapBelow : gap < 2 / q := by
    calc
      gap < 1 / q + 1 / p := twoTailsCross
      _ < 1 / q + 1 / q := by
        simpa [add_comm] using add_lt_add_left reciprocalOrder (1 / q)
      _ = 2 / q := by ring
  have gapMulQ : gap * q < 2 := (lt_div_iff₀ qPositive).mp gapBelow
  exact (lt_div_iff₀ gapPositive).2 (by nlinarith)

/-- In integral cofactor notation, the positive residual after fixing the
smaller tail has numerator at least one.  The mass inequality then gives the
coarse but absolute bound `p < D*q`. -/
theorem larger_tail_denominator_bound (D E p q : ℤ)
    (pPositive : 0 < p)
    (positiveIntegralGap : 1 ≤ E * q - D)
    (massCross : p * (E * q - D) < D * q) :
    p < D * q := by
  have pBelowProduct : p ≤ p * (E * q - D) := by nlinarith
  exact lt_of_le_of_lt pBelowProduct massCross

/-- If the minus-square equation for a two-tail support holds, it admits this
factorization.  Here `D` is the base product and `E = 2D-D'` is its positive
reciprocal-mass deficit numerator. -/
theorem minus_square_factorization (D E p q y : ℤ)
    (minusSquare : y ^ 2 = D * (p + q) - E * p * q) :
    (E * p - D) * (E * q - D) = D ^ 2 - E * y ^ 2 := by
  rw [minusSquare]
  ring

/-- Once the smaller tail lies beyond the reciprocal-mass threshold, the
minus-square equation gives a finite upper bound for the larger tail. -/
theorem larger_tail_bound (D E p q y : ℝ)
    (deficitPositive : 0 < E)
    (smallerBeyondThreshold : D < E * q)
    (minusSquare : y ^ 2 = D * (p + q) - E * p * q) :
    p ≤ (D + D ^ 2 / (E * q - D)) / E := by
  have denominatorPositive : 0 < E * q - D := by linarith
  have factorIdentity :
      (E * p - D) * (E * q - D) = D ^ 2 - E * y ^ 2 := by
    rw [minusSquare]
    ring
  have productBound : (E * p - D) * (E * q - D) ≤ D ^ 2 := by
    rw [factorIdentity]
    nlinarith [sq_nonneg y, le_of_lt deficitPositive]
  have firstFactorBound : E * p - D ≤ D ^ 2 / (E * q - D) := by
    exact (le_div_iff₀ denominatorPositive).2 productBound
  apply (le_div_iff₀ deficitPositive).2
  linarith

/-- The smaller of two ordered tails lies below twice the reciprocal-deficit
threshold.  This turns the apparently free second parameter into a finite
interval once the base deficit is bounded below. -/
theorem smaller_tail_bound (D E p q y : ℝ)
    (baseProductPositive : 0 < D)
    (deficitPositive : 0 < E)
    (tailsOrdered : q < p)
    (smallerBeyondThreshold : D < E * q)
    (minusSquare : y ^ 2 = D * (p + q) - E * p * q) :
    q < 2 * D / E := by
  have denominatorPositive : 0 < E * q - D := by linarith
  have factorIdentity :
      (E * p - D) * (E * q - D) = D ^ 2 - E * y ^ 2 := by
    rw [minusSquare]
    ring
  have productBound : (E * p - D) * (E * q - D) ≤ D ^ 2 := by
    rw [factorIdentity]
    nlinarith [sq_nonneg y, le_of_lt deficitPositive]
  have firstFactorLarger : E * q - D < E * p - D := by
    nlinarith
  have denominatorSquareBound : (E * q - D) ^ 2 < D ^ 2 := by
    have strictProduct := mul_lt_mul_of_pos_right firstFactorLarger denominatorPositive
    nlinarith
  have denominatorBelowD : E * q - D < D := by
    nlinarith
  apply (lt_div_iff₀ deficitPositive).2
  linarith

end Erdos307PairSector
