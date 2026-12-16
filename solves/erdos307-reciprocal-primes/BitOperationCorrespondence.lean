import Mathlib

/-!
# Bit-operation correspondence for the modular-power exponent

The Go modular-power loop tests `exponent & 1 == 1` and updates
`exponent >>= 1`.  The Lean recurrence uses `exponent % 2 = 1` and
`exponent / 2`.  This file proves the corresponding natural-number bit
operations are exactly those arithmetic operations.
-/

namespace Erdos307BitOperation

/-- Source-shaped parity test on a nonnegative exponent. -/
def sourceOdd (exponent : ℕ) : Prop :=
  exponent &&& 1 = 1

/-- Source-shaped one-bit right shift on a nonnegative exponent. -/
def sourceHalf (exponent : ℕ) : ℕ :=
  exponent >>> 1

/-- Masking the low bit is exactly reduction modulo two. -/
theorem and_one_eq_mod_two (exponent : ℕ) :
    exponent &&& 1 = exponent % 2 := by
  rw [Nat.land_comm]
  exact Nat.one_and_eq_mod_two exponent

/-- The Go-shaped low-bit branch condition is the Lean recurrence's parity
condition. -/
theorem sourceOdd_iff_mod_two_eq_one (exponent : ℕ) :
    sourceOdd exponent ↔ exponent % 2 = 1 := by
  simp only [sourceOdd, and_one_eq_mod_two]

/-- Shifting a natural exponent right by one bit is integer division by two. -/
theorem sourceHalf_eq_div_two (exponent : ℕ) :
    sourceHalf exponent = exponent / 2 := by
  simp [sourceHalf, Nat.shiftRight_eq_div_pow]

end Erdos307BitOperation
