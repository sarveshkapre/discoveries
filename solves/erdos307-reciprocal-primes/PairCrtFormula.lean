import Mathlib
import BinaryModPow

/-!
# Concrete two-modulus CRT coefficient formula

The completion-pair checker encodes residues modulo two primes by multiplying
each residue by the other modulus and its modular inverse.  This file proves
the exact natural-number formula correct, assuming the two supplied inverse
congruences.  The separate source-level obligation is then only to justify the
modular exponentiation used to obtain those inverses.
-/

namespace Erdos307PairCrt

/-- The explicit two-coordinate CRT formula used by the Go pair checker. -/
def pairEncode
    (first second inverseSecond inverseFirst left right : ℕ) : ℕ :=
  (left * (second * inverseSecond) +
      right * (first * inverseFirst)) % (first * second)

/-- Mathematical value computed by modular exponentiation with the
prime-minus-two exponent used by the Go source. -/
def fermatInverse (prime value : ℕ) : ℕ :=
  ((value % prime) ^ (prime - 2)) % prime

/-- Fermat's little theorem justifies the prime-minus-two modular inverse used
by the source whenever the prime does not divide the value. -/
theorem fermatInverse_correct
    {prime value : ℕ}
    (primePrime : prime.Prime)
    (notDvd : ¬prime ∣ value) :
    value * fermatInverse prime value ≡ 1 [MOD prime] := by
  have coprime : Nat.Coprime value prime :=
    (primePrime.coprime_iff_not_dvd.mpr notDvd).symm
  have fermat := Nat.ModEq.pow_totient coprime
  rw [Nat.totient_prime primePrime] at fermat
  have exponentIdentity : prime - 2 + 1 = prime - 1 := by
    have := primePrime.two_le
    omega
  have inversePower :
      value ^ (prime - 2) * value ≡ 1 [MOD prime] := by
    rw [← pow_succ, exponentIdentity]
    exact fermat
  have baseReduced :
      value % prime ≡ value [MOD prime] :=
    Nat.mod_modEq value prime
  have powerReduced :
      (value % prime) ^ (prime - 2) ≡
        value ^ (prime - 2) [MOD prime] :=
    baseReduced.pow (prime - 2)
  have inverseReduced :
      fermatInverse prime value ≡
        value ^ (prime - 2) [MOD prime] := by
    have moduloReduced :
        fermatInverse prime value ≡
          (value % prime) ^ (prime - 2) [MOD prime] := by
      simpa [fermatInverse] using
        Nat.mod_modEq ((value % prime) ^ (prime - 2)) prime
    exact moduloReduced.trans powerReduced
  have multiplied := inverseReduced.mul_left value
  exact multiplied.trans (by simpa [mul_comm] using inversePower)

/-- The explicit CRT formula recovers its first input modulo the first
modulus. -/
theorem pairEncode_mod_first
    {first second inverseSecond inverseFirst left right : ℕ}
    (inverseSecondCorrect :
      second * inverseSecond ≡ 1 [MOD first]) :
    pairEncode first second inverseSecond inverseFirst left right ≡
      left [MOD first] := by
  let raw :=
    left * (second * inverseSecond) +
      right * (first * inverseFirst)
  have firstTerm :
      left * (second * inverseSecond) ≡ left [MOD first] := by
    simpa using inverseSecondCorrect.mul_left left
  have secondTerm :
      right * (first * inverseFirst) ≡ 0 [MOD first] := by
    apply Dvd.dvd.modEq_zero_nat
    refine ⟨right * inverseFirst, ?_⟩
    ring
  have rawCorrect : raw ≡ left [MOD first] := by
    have combined := firstTerm.add secondTerm
    simpa [raw] using combined
  have productMultiple : first ∣ first * second := ⟨second, rfl⟩
  have reduced :
      raw % (first * second) ≡ raw [MOD first] :=
    (Nat.mod_modEq raw (first * second)).of_dvd productMultiple
  have encodedCorrect :
      pairEncode first second inverseSecond inverseFirst left right ≡
        raw [MOD first] := by
    simpa [pairEncode, raw] using reduced
  exact encodedCorrect.trans rawCorrect

/-- The explicit CRT formula recovers its second input modulo the second
modulus. -/
theorem pairEncode_mod_second
    {first second inverseSecond inverseFirst left right : ℕ}
    (inverseFirstCorrect :
      first * inverseFirst ≡ 1 [MOD second]) :
    pairEncode first second inverseSecond inverseFirst left right ≡
      right [MOD second] := by
  let raw :=
    left * (second * inverseSecond) +
      right * (first * inverseFirst)
  have firstTerm :
      left * (second * inverseSecond) ≡ 0 [MOD second] := by
    apply Dvd.dvd.modEq_zero_nat
    refine ⟨left * inverseSecond, ?_⟩
    ring
  have secondTerm :
      right * (first * inverseFirst) ≡ right [MOD second] := by
    simpa using inverseFirstCorrect.mul_left right
  have rawCorrect : raw ≡ right [MOD second] := by
    have combined := firstTerm.add secondTerm
    simpa [raw] using combined
  have productMultiple : second ∣ first * second := ⟨first, by ring⟩
  have reduced :
      raw % (first * second) ≡ raw [MOD second] :=
    (Nat.mod_modEq raw (first * second)).of_dvd productMultiple
  have encodedCorrect :
      pairEncode first second inverseSecond inverseFirst left right ≡
        raw [MOD second] := by
    simpa [pairEncode, raw] using reduced
  exact encodedCorrect.trans rawCorrect

/-- The concrete coefficient formula simultaneously recovers both residue
coordinates. -/
theorem pairEncode_correct
    {first second inverseSecond inverseFirst left right : ℕ}
    (inverseSecondCorrect :
      second * inverseSecond ≡ 1 [MOD first])
    (inverseFirstCorrect :
      first * inverseFirst ≡ 1 [MOD second]) :
    pairEncode first second inverseSecond inverseFirst left right ≡
        left [MOD first] ∧
      pairEncode first second inverseSecond inverseFirst left right ≡
        right [MOD second] :=
  ⟨pairEncode_mod_first inverseSecondCorrect,
    pairEncode_mod_second inverseFirstCorrect⟩

/-- For two distinct primes, the exact prime-minus-two coefficient formula
used by the source recovers both coordinate residues. -/
theorem pairEncode_fermat_correct
    {first second left right : ℕ}
    (firstPrime : first.Prime)
    (secondPrime : second.Prime)
    (distinct : first ≠ second) :
    pairEncode first second
        (fermatInverse first second) (fermatInverse second first)
        left right ≡ left [MOD first] ∧
      pairEncode first second
        (fermatInverse first second) (fermatInverse second first)
        left right ≡ right [MOD second] := by
  have coprime : Nat.Coprime first second :=
    (Nat.coprime_primes firstPrime secondPrime).mpr distinct
  have firstNotDvdSecond : ¬first ∣ second :=
    firstPrime.coprime_iff_not_dvd.mp coprime
  have secondNotDvdFirst : ¬second ∣ first :=
    secondPrime.coprime_iff_not_dvd.mp coprime.symm
  exact pairEncode_correct
    (fermatInverse_correct firstPrime firstNotDvdSecond)
    (fermatInverse_correct secondPrime secondNotDvdFirst)

/-- Exact source-loop endpoint: replacing the abstract Fermat powers by the
verified square-and-multiply state machine still recovers both residues. -/
theorem pairEncode_binaryModPow_correct
    {first second left right : ℕ}
    (firstPrime : first.Prime)
    (secondPrime : second.Prime)
    (distinct : first ≠ second) :
    pairEncode first second
        (Erdos307BinaryModPow.binaryModPow second (first - 2) first)
        (Erdos307BinaryModPow.binaryModPow first (second - 2) second)
        left right ≡ left [MOD first] ∧
      pairEncode first second
        (Erdos307BinaryModPow.binaryModPow second (first - 2) first)
        (Erdos307BinaryModPow.binaryModPow first (second - 2) second)
        left right ≡ right [MOD second] := by
  have coprime : Nat.Coprime first second :=
    (Nat.coprime_primes firstPrime secondPrime).mpr distinct
  have firstNotDvdSecond : ¬first ∣ second :=
    firstPrime.coprime_iff_not_dvd.mp coprime
  have secondNotDvdFirst : ¬second ∣ first :=
    secondPrime.coprime_iff_not_dvd.mp coprime.symm
  exact pairEncode_correct
    (Erdos307BinaryModPow.binaryModPow_inverse_correct
      firstPrime firstNotDvdSecond)
    (Erdos307BinaryModPow.binaryModPow_inverse_correct
      secondPrime secondNotDvdFirst)

end Erdos307PairCrt
