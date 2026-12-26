module

public import PrimeDenominator
public import SmallMatrices

@[expose] public section

namespace CompositePartitions

open PowerSeries Matrix Polynomial

local instance : Fact (1 < 2) := ⟨by decide⟩
local instance : Fact (1 < 3) := ⟨by decide⟩
local instance : Fact (1 < 8) := ⟨by decide⟩

private theorem matrix_ext_vec {R : Type*} [Semiring R] {D : ℕ}
    {A B : Matrix (Fin (D + 1)) (Fin (D + 1)) R}
    (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B := by
  ext i j
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using congrFun (h (Pi.single j 1)) i

theorem quotient_degree {R : Type*} [CommRing R] [Nontrivial R]
    (D : ℕ) (Q : Polynomial R)
    (hQ : (1 - Polynomial.X) ^ 5 * Q = digitPolynomial R 6 ^ (D + 1)) :
    Q.natDegree ≤ 5 * D := by
  by_cases hz : Q = 0
  · simp [hz]
  have hd := Polynomial.natDegree_pow_le_of_le (D + 1) (digit_degree_le R 6)
  rw [← hQ, denominator_degree _ _ hz] at hd
  omega

theorem two_power_period (D : ℕ) (Q : (ZMod 2)[X])
    (hQ : (1 - Polynomial.X) ^ 5 * Q = digitPolynomial (ZMod 2) 6 ^ (D + 1)) :
    (transitionMatrix 6 2 D Q) ^ (D + 6) = (transitionMatrix 6 2 D Q) ^ (D + 2) := by
  apply matrix_ext_vec
  intro v
  apply rationalVector_injective D
  rw [← rationalMatrix_iterate D Q (quotient_degree D Q hQ) hQ,
    ← rationalMatrix_iterate D Q (quotient_degree D Q hQ) hQ]
  let F := rationalVector v
  have hD : HasDenominator D F :=
    ⟨vectorPolynomial v, vectorPolynomial_degree v, rfl⟩
  obtain ⟨P, hP, he⟩ : HasDenominator 5 ((rationalStep^[D]) F) := by
    simpa using iterate_reduces 5 D D (fun d _ => step_reduces_two d) hD
  let w := coefficientVector 5 P
  have hew : (rationalStep^[D]) F = rationalVector w := by
    rw [he, rationalVector, vectors_inverse P hP]
  change (rationalStep^[D + 6]) F = (rationalStep^[D + 2]) F
  rw [Nat.add_comm D 6, Function.iterate_add_apply,
    Nat.add_comm D 2, Function.iterate_add_apply, hew,
    rationalMatrix_iterate 5 quotientTwo (quotient_degree 5 quotientTwo quotientTwo_eq) quotientTwo_eq,
    rationalMatrix_iterate 5 quotientTwo (quotient_degree 5 quotientTwo quotientTwo_eq) quotientTwo_eq,
    quotientTwo_matrix, digitTwoModTwo_pow]

theorem three_power_zero (D : ℕ) (Q : (ZMod 3)[X])
    (hQ : (1 - Polynomial.X) ^ 5 * Q = digitPolynomial (ZMod 3) 6 ^ (D + 1)) :
    (transitionMatrix 6 2 D Q) ^ (D + 2) = 0 := by
  apply matrix_ext_vec
  intro v
  apply rationalVector_injective D
  rw [← rationalMatrix_iterate D Q (quotient_degree D Q hQ) hQ]
  let F := rationalVector v
  have hD : HasDenominator D F :=
    ⟨vectorPolynomial v, vectorPolynomial_degree v, rfl⟩
  obtain ⟨P, hP, he⟩ : HasDenominator 2 ((rationalStep^[D]) F) := by
    simpa using iterate_reduces 2 D D (fun d _ => step_reduces_three d) hD
  let w := coefficientVector 2 P
  have hew : (rationalStep^[D]) F = rationalVector w := by
    rw [he, rationalVector, vectors_inverse P hP]
  change (rationalStep^[D + 2]) F = _
  rw [Nat.add_comm D 2, Function.iterate_add_apply, hew,
    rationalMatrix_iterate 2 quotientThree (quotient_degree 2 quotientThree quotientThree_eq)
      quotientThree_eq, quotientThree_matrix, digitTwoModThree_pow]
  simp [rationalVector, vectorPolynomial]

theorem eight_count_period (t : ℕ) (ht : 2 ≤ t) :
    (repeatedCount (t + 16) : ZMod 8) = (repeatedCount t : ZMod 8) := by
  rw [repeatedCount_matrix 6 quotientEight (quotient_degree 6 quotientEight quotientEight_eq) quotientEight_eq,
    repeatedCount_matrix 6 quotientEight (quotient_degree 6 quotientEight quotientEight_eq) quotientEight_eq,
    quotientEight_matrix]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
  rw [show 2 + j + 16 = 18 + j by omega, pow_add, digitTwoModEight_pow, ← pow_add]

theorem eight_count_seed :
    (repeatedCount 16 : ZMod 8) = 4 ∧ (repeatedCount 24 : ZMod 8) = 0 := by
  rw [repeatedCount_matrix 6 quotientEight (quotient_degree 6 quotientEight quotientEight_eq) quotientEight_eq,
    repeatedCount_matrix 6 quotientEight (quotient_degree 6 quotientEight quotientEight_eq) quotientEight_eq,
    quotientEight_matrix, initial_eight_eq]
  exact digitTwoModEight_seed

end CompositePartitions
