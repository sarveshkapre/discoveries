module

public import PrimeSection
public import WolstenholmeBinomial
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

namespace BinaryDilation.UlasZmija62

open PowerSeries PrimeSection
open WolstenholmeScan (prime modulus prime_verified binomial_stable)
open scoped Int

local notation "X₀" => (X : Series)
theorem one_lt_prime : 1 < prime := prime_verified.one_lt

private theorem factor_residue (r : ℕ) :
    (modulus : ℤ) ∣ coeff (prime*(r+1)) (factor prime) := by
  have hpos : (prime-1)+1 = prime := by have := one_lt_prime; omega
  have coeff_power (t : ℕ) :
      coeff t (Y^prime) = ((t+(prime-1)).choose (prime-1) : ℤ) := by
    conv_lhs => rw [← hpos]
    exact coeff_Y_pow (prime-1) t
  unfold factor
  rw [sub_mul, one_mul, map_sub,
    show prime*(r+1) = prime*r+prime by ring, coeff_X_pow_mul, coeff_power, coeff_power]
  have h₁ := Int.natCast_modEq_iff.mpr (binomial_stable (r+1))
  have h₀ := Int.natCast_modEq_iff.mpr (binomial_stable r)
  have h := h₁.sub h₀
  rw [sub_self] at h
  have hr := Int.modEq_zero_iff_dvd.mp h
  simpa only [Nat.mul_succ] using hr

private theorem factor_constant :
    coeff 0 (factor prime) = 1 := by
  have hY : constantCoeff Y = 1 := by simp [← coeff_zero_eq_constantCoeff]
  simp [factor, coeff_zero_eq_constantCoeff, hY, Nat.ne_of_gt prime_verified.pos]

private theorem factor_as_series :
    ∃ E : Series, extract prime (factor prime) = 1 + C (modulus : ℤ) * E := by
  let a (n : ℕ) := coeff n (extract prime (factor prime) - 1)
  have ha (n : ℕ) : (modulus : ℤ) ∣ a n := by
    cases n with
    | zero => simp [a, factor_constant]
    | succ r => simpa [a, coeff_one] using factor_residue r
  refine ⟨mk fun n => a n / modulus, ?_⟩
  ext n
  rw [map_add, coeff_C_mul, coeff_mk]
  have h : (modulus : ℤ) * (a n / modulus) =
      coeff n (extract prime (factor prime)) - coeff n 1 := by
    rw [mul_comm, Int.ediv_mul_cancel (ha n)]
    simp [a, map_sub]
  rw [h]
  ring

/-- With one color parameter, the original count is invariant modulo p^4
under multiplying the index by the verified prime. -/
theorem one_step (n : ℕ) :
    (modulus : ℤ) ∣
      coeff (prime*n) (generating one_lt_prime) - coeff n (generating one_lt_prime) := by
  obtain ⟨E,hE⟩ := factor_as_series
  let D := generating one_lt_prime
  have hd : extract prime D = D * extract prime (factor prime) := by
    calc
      extract prime D = extract prime (expand prime (Nat.ne_of_gt prime_verified.pos) D *
          factor prime) := congrArg (extract prime) (generating_dilate one_lt_prime)
      _ = _ := section_pull (Nat.ne_of_gt prime_verified.pos) _ _
  have hr : extract prime D - D = C (modulus : ℤ) * (D*E) := by
    rw [hd, hE]
    ring
  exact ⟨_, by
    simpa only [map_sub, coeff_section, coeff_C_mul, D] using congrArg (coeff n) hr⟩

theorem two_steps (n : ℕ) :
    (modulus : ℤ) ∣
      coeff (prime^2*n) (generating one_lt_prime) - coeff n (generating one_lt_prime) := by
  have h := dvd_add (one_step (prime*n)) (one_step n)
  convert h using 1
  rw [pow_two, mul_assoc, sub_add_sub_cancel]

/-- The source p-ary coefficient with m colors. -/
noncomputable def dcount {p : ℕ} (hp : p.Prime) (m n : ℕ) : ℤ :=
  coeff n ((generating hp.one_lt)^m)

/-- Even with the equality restricted to m mod p ≠ p−1, the case
p = 16843, m = n = 1 violates the claimed valuation. -/
theorem conjecture_6_2_false :
    ¬ ∀ (p : ℕ) (hp : p.Prime) (m n : ℕ), 3 ≤ p → 0 < m → 0 < n →
      m % p ≠ p - 1 →
      padicValInt p (dcount hp m (p^2*n) - dcount hp m n) =
        padicValNat p n + 2*padicValNat p m + 3 - (if p = 3 then 1 else 0) := by
  intro h
  have h' := h prime prime_verified 1 1 (by decide) (by decide) (by decide) (by decide)
  have oneVal : padicValNat prime 1 = 0 := by
    simp [Nat.padicValNat_def]
  have hd : padicValInt prime
      (coeff (prime^2*1) (generating one_lt_prime) - coeff 1 (generating one_lt_prime)) = 3 := by
    simpa only [oneVal, mul_zero, zero_add, add_zero, show prime ≠ 3 by decide, ↓reduceIte,
      Nat.sub_zero, dcount, pow_one] using h'
  have hdiv := two_steps 1
  have hd' : (prime : ℤ)^4 ∣
      coeff (prime^2*1) (generating one_lt_prime) - coeff 1 (generating one_lt_prime) := by
    simpa only [modulus, Nat.cast_pow] using hdiv
  have hval := (padicValInt_dvd_iff_of_ne_one (p := prime) prime_verified.ne_one _ _).mp hd'
  rcases hval with hz | hbound
  · rw [hz, padicValInt.zero] at hd
    omega
  · omega

#print axioms one_step
#print axioms conjecture_6_2_false

end BinaryDilation.UlasZmija62
