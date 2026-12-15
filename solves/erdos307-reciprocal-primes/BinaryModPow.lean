import Mathlib

/-!
# Correctness of the source-style binary modular-power loop

The Go CRT checkers compute inverses with the usual square-and-multiply loop.
This file models that loop over natural numbers and proves that its return
value is congruent to the requested power.  Fixed-width overflow safety remains
a separate implementation obligation.
-/

namespace Erdos307BinaryModPow

/-- Accumulator form of binary modular exponentiation, matching the state
updates in the Go `modPow` loop. -/
def loop
    (result base exponent modulus : ℕ) : ℕ :=
  if exponentZero : exponent = 0 then
    result
  else
    loop
      (if exponent % 2 = 1 then (result * base) % modulus else result)
      ((base * base) % modulus)
      (exponent / 2)
      modulus
termination_by exponent
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero exponentZero) (by omega)

/-- The public source-style algorithm: reduce the base, set the
accumulator to one, then run the binary loop. -/
def binaryModPow (base exponent modulus : ℕ) : ℕ :=
  loop 1 (base % modulus) exponent modulus

/-- Loop invariant: the current accumulator times the current base to the
remaining exponent is unchanged modulo the modulus. -/
theorem loop_correct
    (result base exponent modulus : ℕ) :
    ((loop result base exponent modulus : ℕ) : ZMod modulus) =
      (result : ZMod modulus) * (base : ZMod modulus) ^ exponent := by
  induction exponent using Nat.strong_induction_on generalizing result base with
  | h exponent inductionHypothesis =>
      rw [loop]
      by_cases exponentZero : exponent = 0
      · simp [exponentZero]
      · rw [dif_neg exponentZero]
        have halfLt : exponent / 2 < exponent :=
          Nat.div_lt_self (Nat.pos_of_ne_zero exponentZero) (by omega)
        rw [inductionHypothesis (exponent / 2) halfLt]
        by_cases odd : exponent % 2 = 1
        · rw [if_pos odd]
          let half := exponent / 2
          have exponentIdentity :
              exponent = 2 * half + 1 := by
            dsimp only [half]
            omega
          have powerIdentity :
              (base : ZMod modulus) ^ exponent =
                (base : ZMod modulus) *
                  ((base : ZMod modulus) * (base : ZMod modulus)) ^
                    half := by
            rw [exponentIdentity, pow_add, pow_mul]
            ring
          rw [powerIdentity]
          simp only [ZMod.natCast_mod, Nat.cast_mul]
          change
            (result : ZMod modulus) * (base : ZMod modulus) *
                ((base : ZMod modulus) * (base : ZMod modulus)) ^
                  (exponent / 2) =
              (result : ZMod modulus) *
                ((base : ZMod modulus) *
                  ((base : ZMod modulus) * (base : ZMod modulus)) ^ half)
          simp only [half]
          ring
        · rw [if_neg odd]
          have even : exponent % 2 = 0 := by
            omega
          let half := exponent / 2
          have exponentIdentity :
              exponent = 2 * half := by
            dsimp only [half]
            omega
          have powerIdentity :
              (base : ZMod modulus) ^ exponent =
                ((base : ZMod modulus) * (base : ZMod modulus)) ^
                  half := by
            rw [exponentIdentity, pow_mul]
            ring
          rw [powerIdentity]
          simp only [ZMod.natCast_mod, Nat.cast_mul]
          simp only [half]

/-- End-to-end correctness of the exact square-and-multiply state machine. -/
theorem binaryModPow_correct
    (base exponent modulus : ℕ) :
    ((binaryModPow base exponent modulus : ℕ) : ZMod modulus) =
      (base : ZMod modulus) ^ exponent := by
  rw [binaryModPow, loop_correct]
  simp

/-- Congruence form used by the CRT coefficient proofs. -/
theorem binaryModPow_modEq
    (base exponent modulus : ℕ) :
    binaryModPow base exponent modulus ≡
      base ^ exponent [MOD modulus] := by
  rw [← ZMod.natCast_eq_natCast_iff]
  simpa only [Nat.cast_pow] using
    binaryModPow_correct base exponent modulus

/-- Prime-modulus endpoint used by the CRT code: the exact binary loop with
exponent `p-2` returns a multiplicative inverse. -/
theorem binaryModPow_inverse_correct
    {prime value : ℕ}
    (primePrime : prime.Prime)
    (notDvd : ¬prime ∣ value) :
    value * binaryModPow value (prime - 2) prime ≡ 1 [MOD prime] := by
  have valueCoprime : value.Coprime prime :=
    (primePrime.coprime_iff_not_dvd.mpr notDvd).symm
  have inversePower :
      value * value ^ (prime - 2) ≡ 1 [MOD prime] := by
    have fermat :=
      Nat.ModEq.pow_card_sub_one_eq_one primePrime valueCoprime
    have exponentIdentity : prime - 1 = (prime - 2) + 1 := by
      have primeAtLeastTwo := primePrime.two_le
      omega
    rw [exponentIdentity, pow_succ] at fermat
    simpa [Nat.mul_comm] using fermat
  exact
    ((binaryModPow_modEq value (prime - 2) prime).mul_left value).trans
      inversePower

/-- The loop preserves the range invariant needed for machine-width analysis:
if both live values begin below a nontrivial modulus, the returned accumulator
is also below it. -/
theorem loop_result_lt_modulus
    (result base exponent modulus : ℕ)
    (modulusOneLt : 1 < modulus)
    (resultLt : result < modulus)
    (baseLt : base < modulus) :
    loop result base exponent modulus < modulus := by
  induction exponent using Nat.strong_induction_on generalizing result base with
  | h exponent inductionHypothesis =>
      rw [loop]
      by_cases exponentZero : exponent = 0
      · simpa [exponentZero] using resultLt
      · rw [dif_neg exponentZero]
        have halfLt : exponent / 2 < exponent :=
          Nat.div_lt_self (Nat.pos_of_ne_zero exponentZero) (by omega)
        apply inductionHypothesis (exponent / 2) halfLt
        · by_cases odd : exponent % 2 = 1
          · rw [if_pos odd]
            exact Nat.mod_lt _ (by omega)
          · rw [if_neg odd]
            exact resultLt
        · exact Nat.mod_lt _ (by omega)

/-- The public modular-power result is always reduced for a nontrivial
modulus. -/
theorem binaryModPow_lt_modulus
    (base exponent modulus : ℕ)
    (modulusOneLt : 1 < modulus) :
    binaryModPow base exponent modulus < modulus := by
  apply loop_result_lt_modulus
  · exact modulusOneLt
  · omega
  · exact Nat.mod_lt _ (by omega)

/-- Numeric width certificate for every multiplication inside production
`modPow`: with modulus at most 787 and both live values reduced, the product is
far below signed 64-bit range. -/
theorem reduced_product_fits_int64
    {left right modulus : ℕ}
    (modulusLe : modulus ≤ 787)
    (leftLt : left < modulus)
    (rightLt : right < modulus) :
    left * right < 2 ^ 63 := by
  have leftLe : left ≤ 786 := by omega
  have rightLe : right ≤ 786 := by omega
  calc
    left * right ≤ 786 * 786 := Nat.mul_le_mul leftLe rightLe
    _ < 2 ^ 63 := by norm_num

end Erdos307BinaryModPow
