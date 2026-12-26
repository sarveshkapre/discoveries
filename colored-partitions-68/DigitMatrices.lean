module

public import RationalDigits
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace CompositePartitions

open PowerSeries Matrix

/-- Coefficient vector of a polynomial, from constant coefficient upwards. -/
def coefficientVector {R : Type*} [Semiring R] (D : ℕ) (P : Polynomial R) :
    Fin (D + 1) → R := fun j => P.coeff j

noncomputable def vectorPolynomial {R : Type*} [Semiring R] {D : ℕ}
    (v : Fin (D + 1) → R) : Polynomial R :=
  ∑ j : Fin (D + 1), Polynomial.monomial j (v j)

theorem vectorPolynomial_degree {R : Type*} [Semiring R] {D : ℕ}
    (v : Fin (D + 1) → R) : (vectorPolynomial v).natDegree ≤ D := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  exact (Polynomial.natDegree_monomial_le _).trans (by have := j.isLt; omega)

theorem vectorPolynomial_coeff {R : Type*} [Semiring R] {D : ℕ}
    (v : Fin (D + 1) → R) (j : Fin (D + 1)) :
    (vectorPolynomial v).coeff j = v j := by
  rw [vectorPolynomial, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · simp
  · intro z _ hz
    simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne hz]
  · simp

theorem vectors_inverse {R : Type*} [Semiring R] {D : ℕ}
    (P : Polynomial R) (hP : P.natDegree ≤ D) :
    vectorPolynomial (coefficientVector D P) = P := by
  ext j
  by_cases hj : j < D + 1
  · exact vectorPolynomial_coeff _ ⟨j, hj⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt
      (vectorPolynomial_degree _) (by omega)),
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP (by omega))]

/-- The matrix with columns obtained by sectioning the monomial basis. -/
def transitionMatrix {R : Type*} [Semiring R] (k d D : ℕ) (Q : Polynomial R) :
    Matrix (Fin (D + 1)) (Fin (D + 1)) R :=
  fun i j => if j.val ≤ k * i.val + d then Q.coeff (k * i.val + d - j.val) else 0

theorem matrix_to_transition {R : Type*} [CommRing R] (k d D : ℕ) (hk : k ≠ 0)
    (Q : Polynomial R) (hQ : Q.natDegree ≤ (k - 1) * D) (v : Fin (D + 1) → R) :
    vectorPolynomial (transitionMatrix k d D Q *ᵥ v) =
      transition k d D Q (vectorPolynomial v) := by
  ext n
  by_cases hn : n < D + 1
  · let i : Fin (D + 1) := ⟨n, hn⟩
    change (vectorPolynomial (transitionMatrix k d D Q *ᵥ v)).coeff i =
      (transition k d D Q (vectorPolynomial v)).coeff i
    rw [vectorPolynomial_coeff, transition_coeff k d D hk Q _ hQ (vectorPolynomial_degree v),
      vectorPolynomial, Finset.sum_mul, Polynomial.finsetSum_coeff]
    unfold Matrix.mulVec dotProduct transitionMatrix
    apply Finset.sum_congr rfl
    intro j _
    rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow_mul']
    by_cases h : j.val ≤ k * i.val + d <;> simp [h, mul_comm]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((vectorPolynomial_degree _).trans_lt (by omega)),
      Polynomial.coeff_eq_zero_of_natDegree_lt ((transition_degree _ _ _ _ _).trans_lt (by omega))]

noncomputable def rationalVector {R : Type*} [CommRing R] {D : ℕ} (v : Fin (D + 1) → R) :
    PowerSeries R := (vectorPolynomial v : PowerSeries R) * geometric R ^ D

theorem rationalVector_injective {R : Type*} [CommRing R] (D : ℕ) :
    Function.Injective (rationalVector (R := R) (D := D)) := by
  intro v w h
  have hn : IsUnit (geometric R ^ D) :=
    (isUnit_iff_constantCoeff.mpr (by simp)).pow _
  have he := Polynomial.coe_injective R (hn.mul_right_cancel h : (vectorPolynomial v : PowerSeries R) =
      (vectorPolynomial w : PowerSeries R))
  funext j
  simpa only [vectorPolynomial_coeff] using congrArg (fun p : Polynomial R => p.coeff j) he

theorem rationalMatrix_iterate {R : Type*} [CommRing R] (D : ℕ)
    (Q : Polynomial R) (hQ : Q.natDegree ≤ 5 * D)
    (hQeq : (1 - Polynomial.X) ^ 5 * Q = digitPolynomial R 6 ^ (D + 1))
    (v : Fin (D + 1) → R) (t : ℕ) :
    (rationalStep^[t]) (rationalVector v) =
      rationalVector ((transitionMatrix 6 2 D Q) ^ t *ᵥ v) := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', ← Matrix.mulVec_mulVec]
      unfold rationalVector
      rw [matrix_to_transition 6 2 D (by decide) Q (by simpa using hQ)]
      exact rationalStep_transition D _ Q (vectorPolynomial_degree _) hQ hQeq

/-- Index with exactly t copies of the digit 2 in base six. -/
def repeatedTwo : ℕ → ℕ
  | 0 => 0
  | t + 1 => 6 * repeatedTwo t + 2

noncomputable def repeatedCount (t : ℕ) : ℕ := count 6 (by decide) 1 (repeatedTwo t)

theorem iterate_source_coeff {R : Type*} [CommRing R] (F : PowerSeries R) (t : ℕ) :
    coeff (repeatedTwo t) (F * sourceSeries R 6 (by decide) 1) =
      coeff 0 ((rationalStep^[t]) F * sourceSeries R 6 (by decide) 1) := by
  induction t generalizing F with
  | zero => rfl
  | succ t ih =>
      rw [Function.iterate_succ_apply, repeatedTwo, ← coeff_sectionSeries 6 2, section_source, ih]

theorem rationalVector_const {R : Type*} [CommRing R] {D : ℕ} (v : Fin (D + 1) → R) :
    constantCoeff (rationalVector v * sourceSeries R 6 (by decide) 1) = v 0 := by
  rw [rationalVector, map_mul, map_mul, map_pow, constantCoeff_geometric,
    constantCoeff_sourceSeries, one_pow, mul_one, mul_one,
    ← coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe]
  exact vectorPolynomial_coeff v 0

theorem basePolynomial_degree {R : Type*} [CommRing R] (D : ℕ) :
    ((1 - Polynomial.X : Polynomial R) ^ D).natDegree ≤ D := by
  have hdeg : (1 - Polynomial.X : Polynomial R).natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans (by simp [Polynomial.natDegree_X_le])
  simpa only [mul_one] using Polynomial.natDegree_pow_le_of_le D hdeg

theorem repeatedCount_matrix {R : Type*} [CommRing R] (D : ℕ)
    (Q : Polynomial R) (hQ : Q.natDegree ≤ 5 * D)
    (hQeq : (1 - Polynomial.X) ^ 5 * Q = digitPolynomial R 6 ^ (D + 1)) (t : ℕ) :
    (repeatedCount t : R) =
      ((transitionMatrix 6 2 D Q) ^ t *ᵥ coefficientVector D ((1 - Polynomial.X) ^ D)) 0 := by
  let v := coefficientVector D ((1 - Polynomial.X : Polynomial R) ^ D)
  have hv : rationalVector v = 1 := by
    simp only [rationalVector, v, vectors_inverse _ (basePolynomial_degree D)]
    simp only [Polynomial.coe_pow, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X]
    rw [← mul_pow, geometric_mul_base, one_pow]
  change (count 6 (by decide) 1 (repeatedTwo t) : R) = (_ *ᵥ v) 0
  rw [← source_coeff_cast, ← one_mul (sourceSeries R 6 (by decide) 1),
    ← hv, iterate_source_coeff, rationalMatrix_iterate D Q hQ hQeq,
    coeff_zero_eq_constantCoeff_apply, rationalVector_const]

end CompositePartitions
