import Mathlib
import BinaryModPow

/-!
# Signed-width safety for the completion-pair modular-power loop

The completion-pair checker calls `modPow` only with support-prime moduli at
most 439.  This file mirrors the loop's recursive states and proves that every
accumulator/base multiplication and square is below `2^63`, so these
intermediate products are safe in positive Go `int64` arithmetic.
-/

namespace Erdos307BinaryModPow

/-- Every multiplication performed along the remaining loop states fits in a
positive signed 64-bit integer. -/
def WidthSafe
    (result base exponent modulus : ℕ) : Prop :=
  if exponentZero : exponent = 0 then
    True
  else
    result * base < 2 ^ 63 ∧
      base * base < 2 ^ 63 ∧
      WidthSafe
        (if exponent % 2 = 1 then (result * base) % modulus else result)
        ((base * base) % modulus)
        (exponent / 2)
        modulus
termination_by exponent
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero exponentZero) (by omega)

/-- Reduced states below a modulus at most 439 satisfy the full recursive
signed-width trace. -/
theorem widthSafe_of_reduced
    (result base exponent modulus : ℕ)
    (modulusPositive : 0 < modulus)
    (modulusBound : modulus ≤ 439)
    (resultReduced : result < modulus)
    (baseReduced : base < modulus) :
    WidthSafe result base exponent modulus := by
  induction exponent using Nat.strong_induction_on generalizing result base with
  | h exponent inductionHypothesis =>
      rw [WidthSafe]
      by_cases exponentZero : exponent = 0
      · simp [exponentZero]
      · rw [dif_neg exponentZero]
        have resultBound : result ≤ 438 := by omega
        have baseBound : base ≤ 438 := by omega
        have resultProductBound :
            result * base < 2 ^ 63 := by
          calc
            result * base ≤ 438 * 438 :=
              Nat.mul_le_mul resultBound baseBound
            _ < 2 ^ 63 := by norm_num
        have squareBound :
            base * base < 2 ^ 63 := by
          calc
            base * base ≤ 438 * 438 :=
              Nat.mul_le_mul baseBound baseBound
            _ < 2 ^ 63 := by norm_num
        have nextResultReduced :
            (if exponent % 2 = 1 then
                (result * base) % modulus
              else result) < modulus := by
          split
          · exact Nat.mod_lt _ modulusPositive
          · exact resultReduced
        have nextBaseReduced :
            (base * base) % modulus < modulus :=
          Nat.mod_lt _ modulusPositive
        have halfLt : exponent / 2 < exponent :=
          Nat.div_lt_self (Nat.pos_of_ne_zero exponentZero) (by omega)
        exact ⟨resultProductBound, squareBound,
          inductionHypothesis (exponent / 2) halfLt
            (if exponent % 2 = 1 then
                (result * base) % modulus
              else result)
            ((base * base) % modulus)
            nextResultReduced nextBaseReduced⟩

/-- Public source-call specialization: initialization with accumulator one and
base reduction is signed-width safe for every modulus between two and 439. -/
theorem binaryModPow_widthSafe
    (base exponent modulus : ℕ)
    (modulusAtLeastTwo : 2 ≤ modulus)
    (modulusBound : modulus ≤ 439) :
    WidthSafe 1 (base % modulus) exponent modulus := by
  apply widthSafe_of_reduced
  · omega
  · exact modulusBound
  · omega
  · exact Nat.mod_lt _ (by omega)

end Erdos307BinaryModPow
