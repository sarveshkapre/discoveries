import Mathlib

/-!
# Unsigned-width bounds for four-coordinate CRT blocks

The cardinality-13 checker groups at most four selected-prime coordinates in
one block. Every support prime is at most 787. These theorems conservatively
bound the source's unreduced coefficient products and four-term sums below
`2^64`.
-/

open scoped BigOperators

namespace Erdos307CrtBlockWidth

/-- One quotient-times-inverse coefficient fits in `uint64` under the frozen
four-prime block bound. -/
theorem coefficient_fits_uint64
    {blockModulus quotient inverse : ℕ}
    (blockBound : blockModulus ≤ 787 ^ 4)
    (quotientBound : quotient ≤ blockModulus)
    (inverseBound : inverse ≤ 786) :
    quotient * inverse < 2 ^ 64 := by
  calc
    quotient * inverse ≤ (787 ^ 4) * 786 :=
      Nat.mul_le_mul (quotientBound.trans blockBound) inverseBound
    _ < 2 ^ 64 := by norm_num

/-- A sum of at most four encoded keys fits in `uint64`, even before the final
reduction modulo the block modulus. -/
theorem four_key_sum_fits_uint64
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (blockModulus : ℕ)
    (key : ι → ℕ)
    (coordinateCount : Fintype.card ι ≤ 4)
    (blockBound : blockModulus ≤ 787 ^ 4)
    (keyBound : ∀ coordinate, key coordinate ≤ blockModulus) :
    (∑ coordinate, key coordinate) < 2 ^ 64 := by
  have termBound :
      ∀ coordinate ∈ (Finset.univ : Finset ι),
        key coordinate ≤ 787 ^ 4 := by
    intro coordinate _
    exact (keyBound coordinate).trans blockBound
  have sumBound :=
    Finset.sum_le_card_nsmul
      (Finset.univ : Finset ι) key (787 ^ 4) termBound
  calc
    (∑ coordinate, key coordinate) ≤
        Fintype.card ι * (787 ^ 4) := by
      simpa [nsmul_eq_mul] using sumBound
    _ ≤ 4 * (787 ^ 4) :=
      Nat.mul_le_mul_right (787 ^ 4) coordinateCount
    _ < 2 ^ 64 := by norm_num

/-- The conservative worst-case sum of four
`residue * (quotient * inverse)` terms fits in `uint64`. -/
theorem four_coefficient_term_sum_fits_uint64
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (blockModulus : ℕ)
    (residue quotient inverse : ι → ℕ)
    (coordinateCount : Fintype.card ι ≤ 4)
    (blockBound : blockModulus ≤ 787 ^ 4)
    (residueBound : ∀ coordinate, residue coordinate ≤ 786)
    (quotientBound : ∀ coordinate, quotient coordinate ≤ blockModulus)
    (inverseBound : ∀ coordinate, inverse coordinate ≤ 786) :
    (∑ coordinate,
        residue coordinate * (quotient coordinate * inverse coordinate)) <
      2 ^ 64 := by
  let ceiling := 786 * ((787 ^ 4) * 786)
  have termBound :
      ∀ coordinate ∈ (Finset.univ : Finset ι),
        residue coordinate * (quotient coordinate * inverse coordinate) ≤
          ceiling := by
    intro coordinate _
    exact Nat.mul_le_mul
      (residueBound coordinate)
      (Nat.mul_le_mul
        ((quotientBound coordinate).trans blockBound)
        (inverseBound coordinate))
  have sumBound :=
    Finset.sum_le_card_nsmul
      (Finset.univ : Finset ι)
      (fun coordinate =>
        residue coordinate * (quotient coordinate * inverse coordinate))
      ceiling termBound
  calc
    (∑ coordinate,
        residue coordinate * (quotient coordinate * inverse coordinate)) ≤
        Fintype.card ι * ceiling := by
      simpa [nsmul_eq_mul] using sumBound
    _ ≤ 4 * ceiling :=
      Nat.mul_le_mul_right ceiling coordinateCount
    _ < 2 ^ 64 := by
      norm_num [ceiling]

end Erdos307CrtBlockWidth
