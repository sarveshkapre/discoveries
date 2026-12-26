module

public import WolstenholmeCertificate
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

namespace WolstenholmeScan

open Finset
open scoped Nat

set_option maxRecDepth 8192 in
theorem prime_verified : prime.Prime := by norm_num [prime]

private abbrev Residue := ZMod modulus

private theorem nilpotent (r : ℕ) : (((prime*r : ℕ) : Residue))^4 = 0 := by
  rw [Nat.cast_mul, mul_pow, ← Nat.cast_pow]
  change (modulus : Residue) * (r : Residue)^4 = 0
  rw [ZMod.natCast_self, zero_mul]

private theorem value_at_multiple (r : ℕ) :
    value final (((prime*r : ℕ) : Residue)) = (final.constant : Residue) := by
  have h₁ : (final.linear : Residue) * (prime : Residue) = 0 := by decide +kernel
  have h₂ : (final.quadratic : Residue) * (prime : Residue)^2 = 0 := by decide +kernel
  have h₃ : (final.cubic : Residue) * (prime : Residue)^3 = 0 := by decide +kernel
  rw [Nat.cast_mul, value]
  calc
    _ = (final.constant : Residue) +
        ((final.linear : Residue) * (prime : Residue))*(r : Residue) +
        ((final.quadratic : Residue) * (prime : Residue)^2)*(r : Residue)^2 +
        ((final.cubic : Residue) * (prime : Residue)^3)*(r : Residue)^3 := by ring
    _ = _ := by simp [h₁,h₂,h₃]

private theorem product_stable (r : ℕ) :
    (∏ a ∈ range (prime-1), (((prime*r+1+a : ℕ) : Residue))) =
      (∏ a ∈ range (prime-1), (((1+a : ℕ) : Residue))) := by
  have h := run_value 1 (prime-1) initial (((prime*r : ℕ) : Residue)) (nilpotent r)
  have h0 := run_value (n := modulus) 1 (prime-1) initial 0 (by simp)
  rw [scan_certificate, value_at_multiple] at h
  rw [scan_certificate] at h0
  simp only [value, zero_pow (by decide : 2 ≠ 0), zero_pow (by decide : 3 ≠ 0),
    mul_zero, add_zero, initial, Nat.cast_zero, Nat.cast_one, mul_one] at h0
  simp only [value, initial, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, mul_one] at h
  rw [← h0, h]
  apply prod_congr rfl
  intro i _
  push_cast
  ring

theorem binomial_stable (r : ℕ) :
    (prime*r+(prime-1)).choose (prime-1) ≡ 1 [MOD modulus] := by
  have h := product_stable r
  simp_rw [← Nat.cast_prod, ← Nat.ascFactorial_eq_prod_range,
    Nat.ascFactorial_eq_factorial_mul_choose] at h
  have hfac : Nat.Coprime modulus (prime-1)! :=
    (prime_verified.coprime_factorial_of_lt (by norm_num [prime] : prime-1 < prime)).pow_left _
  apply Nat.ModEq.cancel_left_of_coprime hfac
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa only [Nat.zero_add, Nat.choose_self, Nat.mul_one] using h

end WolstenholmeScan
