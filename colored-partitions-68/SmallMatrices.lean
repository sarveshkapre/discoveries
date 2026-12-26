module

public import DigitMatrices
public import RepeatedTwo

@[expose] public section

namespace CompositePartitions

open Polynomial Matrix

noncomputable def quotientTwo : (ZMod 2)[X] :=
  1 + X + X ^ 4 + X ^ 5
       + X ^ 12 + X ^ 13 + X ^ 20 + X ^ 21
       + X ^ 24 + X ^ 25

theorem quotientTwo_eq :
    (1 - X) ^ 5 * quotientTwo = digitPolynomial (ZMod 2) 6 ^ (5 + 1) := by
  have hz : (2 : (ZMod 2)[X]) = 0 := by
    rw [← Polynomial.C_ofNat, show (2 : ZMod 2) = 0 by decide, map_zero]
  calc
    _ = digitPolynomial (ZMod 2) 6 ^ (5 + 1) +
        2 * (-5 * X - 8 * X ^ 2 - 28 * X ^ 3 - 65 * X ^ 4
       - 126 * X ^ 5 - 226 * X ^ 6 - 378 * X ^ 7 - 583 * X ^ 8
       - 831 * X ^ 9 - 1124 * X ^ 10 - 1428 * X ^ 11 - 1715 * X ^ 12
       - 1955 * X ^ 13 - 2108 * X ^ 14 - 2166 * X ^ 15 - 2113 * X ^ 16
       - 1951 * X ^ 17 - 1716 * X ^ 18 - 1428 * X ^ 19 - 1123 * X ^ 20
       - 835 * X ^ 21 - 578 * X ^ 22 - 378 * X ^ 23 - 230 * X ^ 24
       - 126 * X ^ 25 - 61 * X ^ 26 - 28 * X ^ 27 - 13 * X ^ 28
       - X ^ 29 - X ^ 30) := by
      unfold quotientTwo digitPolynomial
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero]
      ring
    _ = _ := by rw [hz, zero_mul, add_zero]

theorem quotientTwo_matrix :
    transitionMatrix 6 2 5 quotientTwo = digitTwoModTwo := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [transitionMatrix, quotientTwo, digitTwoModTwo, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_natCast_mul, Polynomial.coeff_X,
      Polynomial.coeff_one]

noncomputable def quotientThree : (ZMod 3)[X] :=
  1 + 2 * X + X ^ 9 + 2 * X ^ 10

theorem quotientThree_eq :
    (1 - X) ^ 5 * quotientThree = digitPolynomial (ZMod 3) 6 ^ (2 + 1) := by
  have hz : (3 : (ZMod 3)[X]) = 0 := by
    rw [← Polynomial.C_ofNat, show (3 : ZMod 3) = 0 by decide, map_zero]
  calc
    _ = digitPolynomial (ZMod 3) 6 ^ (2 + 1) +
        3 * (-2 * X - 2 * X ^ 2 - 10 * X ^ 4 - 4 * X ^ 5
       - 9 * X ^ 6 - 9 * X ^ 7 - 9 * X ^ 8 - 8 * X ^ 9
       - 8 * X ^ 10 - 5 * X ^ 11 - 7 * X ^ 13 + 2 * X ^ 14
       - X ^ 15) := by
      unfold quotientThree digitPolynomial
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero]
      ring
    _ = _ := by rw [hz, zero_mul, add_zero]

theorem quotientThree_matrix :
    transitionMatrix 6 2 2 quotientThree = digitTwoModThree := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [transitionMatrix, quotientThree, digitTwoModThree, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_natCast_mul, Polynomial.coeff_X,
      Polynomial.coeff_one]

noncomputable def quotientEight : (ZMod 8)[X] :=
  1 + 4 * X + 6 * X ^ 2 + 4 * X ^ 3
       + 5 * X ^ 4 + X ^ 6 + 4 * X ^ 7 + 4 * X ^ 8
       + 4 * X ^ 9 + X ^ 10 + 3 * X ^ 12 + 4 * X ^ 13
       + 4 * X ^ 14 + 4 * X ^ 15 + 4 * X ^ 16 + 4 * X ^ 17
       + 5 * X ^ 18 + 7 * X ^ 20 + 4 * X ^ 21 + 4 * X ^ 22
       + 4 * X ^ 23 + 7 * X ^ 24 + 3 * X ^ 26 + 4 * X ^ 27
       + 2 * X ^ 28 + 4 * X ^ 29 + 7 * X ^ 30

theorem quotientEight_eq :
    (1 - X) ^ 5 * quotientEight = digitPolynomial (ZMod 8) 6 ^ (6 + 1) := by
  have hz : (8 : (ZMod 8)[X]) = 0 := by
    rw [← Polynomial.C_ofNat, show (8 : ZMod 8) = 0 by decide, map_zero]
  calc
    _ = digitPolynomial (ZMod 8) 6 ^ (6 + 1) +
        8 * (-X - 4 * X ^ 2 - 10 * X ^ 3 - 25 * X ^ 4
       - 61 * X ^ 5 - 110 * X ^ 6 - 213 * X ^ 7 - 349 * X ^ 8
       - 551 * X ^ 9 - 819 * X ^ 10 - 1141 * X ^ 11 - 1516 * X ^ 12
       - 1909 * X ^ 13 - 2289 * X ^ 14 - 2625 * X ^ 15 - 2871 * X ^ 16
       - 3002 * X ^ 17 - 3002 * X ^ 18 - 2872 * X ^ 19 - 2620 * X ^ 20
       - 2299 * X ^ 21 - 1899 * X ^ 22 - 1521 * X ^ 23 - 1140 * X ^ 24
       - 820 * X ^ 25 - 546 * X ^ 26 - 359 * X ^ 27 - 203 * X ^ 28
       - 115 * X ^ 29 - 60 * X ^ 30 - 26 * X ^ 31 - 6 * X ^ 32
       - 10 * X ^ 33 + 3 * X ^ 34 - X ^ 35) := by
      unfold quotientEight digitPolynomial
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero]
      ring
    _ = _ := by rw [hz, zero_mul, add_zero]

theorem quotientEight_matrix :
    transitionMatrix 6 2 6 quotientEight = digitTwoModEight := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [transitionMatrix, quotientEight, digitTwoModEight, Polynomial.coeff_add,
      Polynomial.coeff_X_pow, Polynomial.coeff_natCast_mul, Polynomial.coeff_X,
      Polynomial.coeff_one]

theorem initial_eight_eq :
    coefficientVector 6 ((1 - X : (ZMod 8)[X]) ^ 6) = initialModEight := by
  have he : (1 - X : (ZMod 8)[X]) ^ 6 =
      1 - 6 * X + 15 * X ^ 2 - 20 * X ^ 3 + 15 * X ^ 4 - 6 * X ^ 5 + X ^ 6 := by ring
  rw [he]
  funext i
  fin_cases i <;>
    norm_num [coefficientVector, initialModEight, Polynomial.coeff_add, Polynomial.coeff_sub,
      Polynomial.coeff_X_pow, Polynomial.coeff_natCast_mul, Polynomial.coeff_X,
      Polynomial.coeff_one] <;> decide

end CompositePartitions
