module

public import BinomialDigitFactors

@[expose] public section

namespace CompositePartitions

open Polynomial
open scoped Function

private theorem difference_linear {R : Type*} [CommRing R] :
    ∃ D : Polynomial R →ₗ[R] Polynomial R, ∀ P, D P = backwardDifference P := by
  refine ⟨{ toFun := backwardDifference, map_add' := ?_, map_smul' := ?_ }, fun _ => rfl⟩
  · intro P Q
    simp only [backwardDifference, add_comp]
    ring
  · intro a P
    simp [backwardDifference, smul_eq_C_mul, mul_comp, mul_sub]

theorem iterate_difference_add {R : Type*} [CommRing R] (m : ℕ) (P Q : Polynomial R) :
    backwardDifference^[m] (P + Q) = backwardDifference^[m] P + backwardDifference^[m] Q := by
  obtain ⟨D, hD⟩ := difference_linear (R := R)
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ih, ← hD, map_add]

theorem iterate_difference_smul {R : Type*} [CommRing R] (m : ℕ) (a : R) (P : Polynomial R) :
    backwardDifference^[m] (a • P) = a • backwardDifference^[m] P := by
  obtain ⟨D, hD⟩ := difference_linear (R := R)
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Function.iterate_succ_apply', ih, ← hD, map_smul]

theorem iterate_difference_zero {R : Type*} [CommRing R] (m : ℕ) :
    backwardDifference^[m] (0 : Polynomial R) = 0 := by
  obtain ⟨D, hD⟩ := difference_linear (R := R)
  induction m with
  | zero => rfl
  | succ m ih => simp only [Function.iterate_succ_apply', ih, ← hD, map_zero]

private theorem negative_iterate_difference {R : Type*} [CommRing R]
    (P : Polynomial R) (m : ℕ) (hP : ∀ j : ℕ, 0 < j → j ≤ m → P.eval (-(j : R)) = 0)
    (r j : ℕ) (hj : 0 < j) (hb : j + r ≤ m) :
    (backwardDifference^[r] P).eval (-(j : R)) = 0 := by
  induction r generalizing j with
  | zero => exact hP j hj (by omega)
  | succ r ih =>
    rw [Function.iterate_succ_apply', backwardDifference, eval_sub, eval_comp, eval_sub,
      eval_X, eval_one, show -(j : R) - 1 = -((j + 1 : ℕ) : R) by push_cast; ring,
      ih j hj (by omega), ih (j + 1) (by omega) (by omega), sub_zero]

theorem indexPolynomialSeries_iterate_difference {R : Type*} [CommRing R]
    (P : Polynomial R) (m : ℕ) (hP : ∀ j : ℕ, 0 < j → j ≤ m → P.eval (-(j : R)) = 0) :
    indexPolynomialSeries (backwardDifference^[m] P) =
      indexPolynomialSeries P * (1 - PowerSeries.X) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', indexPolynomialSeries_backwardDifference,
      ih (fun j hj hle => hP j hj (by omega)), pow_succ, mul_assoc]
    simpa using negative_iterate_difference P (m + 1) hP m 1 (by omega) (by omega)

theorem binomialPolynomial_eval_neg_nat {R : Type*} [Field R] [CharZero R]
    (k r : ℕ) (hr : 0 < r) (hrk : r ≤ k) :
    (binomialPolynomial R k).eval (-(r : R)) = 0 := by
  rw [binomialPolynomial, eval_mul, eval_C, risingPolynomial, eval_comp, eval_add, eval_X, eval_one]
  have hz : (ascPochhammer R k).eval (-(r : R) + 1) = 0 := by
    apply (ascPochhammer_eval_eq_zero_iff k _).mpr
    refine ⟨r - 1, by omega, ?_⟩
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    ring
  rw [hz, mul_zero]

theorem colored_digit_boundary {R : Type*} [Field R] [CharZero R]
    (k d m : ℕ) (hd : d < k) (F : Polynomial R)
    (j : ℕ) (hj : 0 < j) (hjm : j ≤ m) :
    ((binomialPolynomial R (k * m) * F).comp (digitArgument R k d)).eval (-(j : R)) = 0 := by
  have hprod : k ≤ k * j := by simpa using Nat.mul_le_mul_left k hj
  have hkj : d ≤ k * j := hd.le.trans hprod
  rw [eval_comp, eval_mul, digitArgument, eval_add, eval_mul, eval_C, eval_X, eval_C,
    show (k : R) * -(j : R) + (d : R) = -((k * j - d : ℕ) : R) by
      rw [Nat.cast_sub hkj, Nat.cast_mul]; ring,
    binomialPolynomial_eval_neg_nat (k * m) (k * j - d) (by omega)
      ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left k hjm)), zero_mul]

theorem colored_digit_step_rising {R : Type*} [Field R] [CharZero R]
    (k d m j : ℕ) (hd : d < k) :
    sectionSeries k d (indexPolynomialSeries (risingPolynomial R j) * oneColorFactor R k ^ m) =
      indexPolynomialSeries (backwardDifference^[m]
        ((binomialPolynomial R (k * m) * translatedRising R (k * m) j).comp
          (digitArgument R k d))) := by
  let B := (binomialPolynomial R (k * m) * translatedRising R (k * m) j).comp
    (digitArgument R k d)
  rw [indexPolynomialSeries_iterate_difference B m
    (colored_digit_boundary k d m hd (translatedRising R (k * m) j))]
  have hk : k ≠ 0 := by omega
  have hexpand : PowerSeries.expand (R := R) k hk ((1 - PowerSeries.X) ^ m) =
      (1 - PowerSeries.X ^ k) ^ m := by rw [map_pow, map_sub, map_one, PowerSeries.expand_X]
  rw [oneColorFactor, mul_pow, ← pow_mul, ← mul_assoc, ← hexpand, section_expand_factor k d hk hd]
  congr 1
  ext n
  simp only [coeff_sectionSeries, coeff_indexPolynomialSeries, B, digitArgument, eval_comp,
    eval_add, eval_mul, eval_C, eval_X]
  rw [risingPolynomial_series, mul_assoc, ← pow_add, show j + 1 + k * m = k * m + j + 1 by omega,
    PowerSeries.coeff_C_mul, coeff_geometric_pow_succ]
  have hh := congrArg (fun P : Polynomial R => P.eval ((k * n + d : ℕ) : R))
    (binomial_mul_translated (R := R) (k * m) j)
  rw [show (k : R) * (n : R) + (d : R) = (↑(k * n + d) : R) by push_cast; rfl,
    binomialPolynomial_eval_nat]
  simp only [eval_mul, eval_C, binomialPolynomial_eval_nat] at hh
  simpa only [Nat.cast_add, Nat.cast_mul] using hh.symm

theorem colored_digit_step {R : Type*} [Field R] [CharZero R]
    (k d m N : ℕ) (hd : d < k) (a : ℕ → R) :
    sectionSeries k d (indexPolynomialSeries
      (∑ j ∈ Finset.range N, C (a j) * risingPolynomial R j) * oneColorFactor R k ^ m) =
      indexPolynomialSeries (backwardDifference^[m]
        ((binomialPolynomial R (k * m) *
          (∑ j ∈ Finset.range N, C (a j) * translatedRising R (k * m) j)).comp
          (digitArgument R k d))) := by
  induction N with
  | zero =>
    simp only [Finset.sum_range_zero, map_zero, zero_mul, mul_zero, zero_comp, iterate_difference_zero]
    ext n
    simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, map_add, add_mul]
    have hadd (F G : PowerSeries R) : sectionSeries k d (F + G) =
        sectionSeries k d F + sectionSeries k d G := by ext n; simp
    rw [hadd, ih, ← smul_eq_C_mul, map_smul, smul_mul_assoc]
    have hsmul (F : PowerSeries R) : sectionSeries k d (a N • F) =
        a N • sectionSeries k d F := by ext n; simp
    rw [hsmul, colored_digit_step_rising k d m N hd, ← map_smul, ← map_add]
    congr 1
    rw [mul_add, add_comp, iterate_difference_add, ← iterate_difference_smul]
    congr 1
    simp only [smul_eq_C_mul, mul_comp, C_comp]
    ring

theorem colored_section_source {R : Type*} [CommRing R] (k d m : ℕ) (hk : 2 ≤ k)
    (hd : d < k) (F : PowerSeries R) :
    sectionSeries k d (F * sourceSeries R k hk m) =
      sectionSeries k d (F * oneColorFactor R k ^ m) * sourceSeries R k hk m := by
  have hk0 : k ≠ 0 := by omega
  have hm : sourceSeries R k hk m = (sourceSeries R k hk 1) ^ m := by
    simp only [sourceSeries, Nat.mul_one, pow_one, mul_pow, ← pow_mul]
  let Y := geometric R
  let X : PowerSeries R := PowerSeries.X
  have hpower : (1 - X) ^ (k - 1) * sourceSeries R k hk 1 =
      (digitPolynomial R k : PowerSeries R) * PowerSeries.expand k hk0 (sourceSeries R k hk 1) := by
    simpa only [X, Nat.mul_one, pow_one] using (source_mahler (R := R) k hk 1)
  have hfactor : oneColorFactor R k = Y ^ (k - 1) * (digitPolynomial R k : PowerSeries R) := by
    have he := expand_base (R := R) k hk0
    rw [map_sub, map_one, PowerSeries.expand_X] at he
    have hY : Y ^ k = Y ^ (k - 1) * Y := by
      conv_lhs => rw [show k = k - 1 + 1 by omega]
      exact pow_succ Y (k - 1)
    change Y ^ k * (1 - PowerSeries.X ^ k) = _
    rw [he, hY]
    have hu : (1 - PowerSeries.X) * Y = 1 := geometric_mul_base
    linear_combination (Y ^ (k - 1) * (digitPolynomial R k : PowerSeries R)) * hu
  have hOne : sourceSeries R k hk 1 =
      oneColorFactor R k * PowerSeries.expand k hk0 (sourceSeries R k hk 1) := by
    rw [hfactor, mul_assoc, ← hpower, ← mul_assoc, ← mul_pow, mul_comm Y,
      geometric_mul_base, one_pow, one_mul]
  have h : sourceSeries R k hk m =
      oneColorFactor R k ^ m * PowerSeries.expand k hk0 (sourceSeries R k hk m) := by
    nth_rw 1 [hm, hOne]
    rw [mul_pow, hm, map_pow]
  conv_lhs => rw [h, ← mul_assoc]
  exact section_expand_factor k d hk0 hd _ _

end CompositePartitions
