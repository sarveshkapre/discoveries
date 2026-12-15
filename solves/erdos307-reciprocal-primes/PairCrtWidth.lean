import Mathlib
import PairCrtFormula

/-!
# Signed-width bounds for the completion-pair CRT formula

The completion-pair checker evaluates its two-coordinate CRT formula in
positive Go `int64` arithmetic before reducing modulo the product of the two
support primes. Every relevant support prime is at most 439. These theorems
bound the coefficients, unreduced numerator, and modulus below `2^63`.
-/

namespace Erdos307PairCrt

/-- The unreduced numerator evaluated by the source before its final `%`. -/
def pairRaw
    (first second inverseSecond inverseFirst left right : ℕ) : ℕ :=
  left * (second * inverseSecond) +
    right * (first * inverseFirst)

/-- Either modulus-times-inverse CRT coefficient fits in positive `int64`. -/
theorem pairCoefficient_fits_int64
    {modulus inverse : ℕ}
    (modulusBound : modulus ≤ 439)
    (inverseBound : inverse < 439) :
    modulus * inverse < 2 ^ 63 := by
  have inverseLe : inverse ≤ 438 := by omega
  calc
    modulus * inverse ≤ 439 * 438 :=
      Nat.mul_le_mul modulusBound inverseLe
    _ < 2 ^ 63 := by norm_num

/-- The pair modulus itself fits in positive `int64`. -/
theorem pairModulus_fits_int64
    {first second : ℕ}
    (firstBound : first ≤ 439)
    (secondBound : second ≤ 439) :
    first * second < 2 ^ 63 := by
  calc
    first * second ≤ 439 * 439 :=
      Nat.mul_le_mul firstBound secondBound
    _ < 2 ^ 63 := by norm_num

/-- The complete unreduced pair-CRT numerator fits in positive `int64`.

The four strict range hypotheses are exactly the ranges supplied by reduced
modular inverses and reduced completion targets in the source.
-/
theorem pairRaw_fits_int64
    {first second inverseSecond inverseFirst left right : ℕ}
    (firstBound : first ≤ 439)
    (secondBound : second ≤ 439)
    (inverseSecondLt : inverseSecond < first)
    (inverseFirstLt : inverseFirst < second)
    (leftLt : left < first)
    (rightLt : right < second) :
    pairRaw first second inverseSecond inverseFirst left right < 2 ^ 63 := by
  have inverseSecondLe : inverseSecond ≤ 438 := by omega
  have inverseFirstLe : inverseFirst ≤ 438 := by omega
  have leftLe : left ≤ 438 := by omega
  have rightLe : right ≤ 438 := by omega
  calc
    pairRaw first second inverseSecond inverseFirst left right ≤
        438 * (439 * 438) + 438 * (439 * 438) := by
      unfold pairRaw
      exact Nat.add_le_add
        (Nat.mul_le_mul leftLe
          (Nat.mul_le_mul secondBound inverseSecondLe))
        (Nat.mul_le_mul rightLe
          (Nat.mul_le_mul firstBound inverseFirstLe))
    _ < 2 ^ 63 := by norm_num

/-- The public encoder is exactly the raw expression reduced modulo the pair
product. -/
theorem pairEncode_eq_pairRaw_mod
    (first second inverseSecond inverseFirst left right : ℕ) :
    pairEncode first second inverseSecond inverseFirst left right =
      pairRaw first second inverseSecond inverseFirst left right %
        (first * second) := by
  rfl

end Erdos307PairCrt
