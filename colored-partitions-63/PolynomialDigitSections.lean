module

public import RationalDigits
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.WellKnown

@[expose] public section

namespace CompositePartitions

open Polynomial
open scoped BigOperators

noncomputable def risingPolynomial (R : Type*) [Semiring R] (j : ℕ) : Polynomial R :=
  (ascPochhammer R j).comp (Polynomial.X + 1)

noncomputable def indexPolynomialSeries {R : Type*} [CommSemiring R] :
    Polynomial R →ₗ[R] PowerSeries R where
  toFun P := PowerSeries.mk fun n => P.eval (n : R)
  map_add' P Q := by ext n; simp [PowerSeries.coeff_mk]
  map_smul' a P := by ext n; simp [PowerSeries.coeff_mk]

@[simp] theorem coeff_indexPolynomialSeries {R : Type*} [CommSemiring R]
    (P : Polynomial R) (n : ℕ) :
    PowerSeries.coeff n (indexPolynomialSeries P) = P.eval (n : R) := by
  change PowerSeries.coeff n (PowerSeries.mk fun k => P.eval (k : R)) = _
  rw [PowerSeries.coeff_mk]

theorem risingPolynomial_eval_nat {R : Type*} [CommSemiring R] (j n : ℕ) :
    (risingPolynomial R j).eval (n : R) = (j.factorial : R) * ((n + j).choose j : R) := by
  rw [risingPolynomial, eval_comp, eval_add, eval_X, eval_one, ← Nat.cast_succ,
    ascPochhammer_nat_eq_natCast_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose]
  simp

theorem coeff_geometric_pow_succ {R : Type*} [CommRing R] (j n : ℕ) :
    PowerSeries.coeff n (geometric R ^ (j + 1)) = ((n + j).choose j : R) := by
  change PowerSeries.coeff n ((PowerSeries.mk 1 : PowerSeries R) ^ (j + 1)) = _
  rw [PowerSeries.mk_one_pow_eq_mk_choose_add, PowerSeries.coeff_mk, Nat.add_comm]

theorem risingPolynomial_series {R : Type*} [CommRing R] (j : ℕ) :
    indexPolynomialSeries (risingPolynomial R j) =
      PowerSeries.C (j.factorial : R) * geometric R ^ (j + 1) := by
  ext n
  rw [coeff_indexPolynomialSeries, PowerSeries.coeff_C_mul, coeff_geometric_pow_succ,
    risingPolynomial_eval_nat]

noncomputable def binomialPolynomial (R : Type*) [Field R] (j : ℕ) : Polynomial R :=
  C ((j.factorial : R)⁻¹) * risingPolynomial R j

noncomputable def translatedRising (R : Type*) [Field R] (k j : ℕ) : Polynomial R :=
  C (((k + j).choose j : R)⁻¹) * (risingPolynomial R j).comp (Polynomial.X + C (k : R))

theorem binomialPolynomial_eval_nat {R : Type*} [Field R] [CharZero R] (j n : ℕ) :
    (binomialPolynomial R j).eval (n : R) = ((n + j).choose j : R) := by
  rw [binomialPolynomial, eval_mul, eval_C, risingPolynomial_eval_nat, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero j), one_mul]

theorem binomialPolynomial_eval_negative_digit {R : Type*} [Field R] [CharZero R]
    (k d : ℕ) (hd : d < k) : (binomialPolynomial R k).eval ((d : R) - (k : R)) = 0 := by
  rw [binomialPolynomial, eval_mul, eval_C, risingPolynomial, eval_comp, eval_add, eval_X, eval_one]
  have hz : (ascPochhammer R k).eval ((d : R) - (k : R) + 1) = 0 := by
    apply (ascPochhammer_eval_eq_zero_iff k _).mpr
    refine ⟨k - d - 1, by omega, ?_⟩
    rw [Nat.cast_sub (by omega : 1 ≤ k - d), Nat.cast_sub hd.le]
    ring
  rw [hz, mul_zero]

theorem binomial_mul_translated {R : Type*} [Field R] [CharZero R] (k j : ℕ) :
    binomialPolynomial R k * translatedRising R k j =
      C (j.factorial : R) * binomialPolynomial R (k + j) := by
  have hchoose : (j.factorial : R) * (k.factorial : R) * ((k + j).choose j : R) =
      ((k + j).factorial : R) := by
    have h := Nat.add_choose_mul_factorial_mul_factorial k j
    exact_mod_cast (show j.factorial * k.factorial * (k + j).choose j = (k + j).factorial by
      simpa only [mul_comm, mul_left_comm, mul_assoc] using h)
  have hscalar : (k.factorial : R)⁻¹ * ((k + j).choose j : R)⁻¹ =
      (j.factorial : R) * ((k + j).factorial : R)⁻¹ := by
    have h₁ : (k.factorial : R) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have h₂ : ((k + j).choose j : R) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : j ≤ k + j)).ne'
    have h₃ : ((k + j).factorial : R) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k + j)
    field_simp
    linear_combination -hchoose
  have hprod : risingPolynomial R k * (risingPolynomial R j).comp (Polynomial.X + C (k : R)) =
      risingPolynomial R (k + j) := by
    have h := congrArg (fun P : Polynomial R => P.comp (Polynomial.X + 1)) (ascPochhammer_mul R k j)
    simp only [mul_comp, comp_assoc, add_comp, X_comp, ← C_eq_natCast, C_comp, add_assoc] at h
    unfold risingPolynomial
    rw [comp_assoc, add_comp, X_comp, one_comp, add_assoc, add_comm (C (k : R)) 1]
    exact h
  unfold binomialPolynomial translatedRising
  calc
    _ = C ((k.factorial : R)⁻¹ * ((k + j).choose j : R)⁻¹) *
        (risingPolynomial R k * (risingPolynomial R j).comp (Polynomial.X + C (k : R))) := by
      rw [C_mul]; ring
    _ = _ := by rw [hscalar, hprod, C_mul, mul_assoc]

noncomputable def digitArgument (R : Type*) [Semiring R] (k d : ℕ) : Polynomial R :=
  C (k : R) * Polynomial.X + C (d : R)

noncomputable def backwardDifference {R : Type*} [Ring R] (P : Polynomial R) : Polynomial R :=
  P - P.comp (Polynomial.X - 1)

theorem indexPolynomialSeries_backwardDifference {R : Type*} [CommRing R]
    (P : Polynomial R) (hP : P.eval (-1 : R) = 0) :
    indexPolynomialSeries (backwardDifference P) = indexPolynomialSeries P * (1 - PowerSeries.X) := by
  ext n
  simp only [backwardDifference, coeff_indexPolynomialSeries, eval_sub, eval_comp, eval_X,
    eval_one, mul_sub, mul_one, map_sub]
  cases n with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff, hP]
  | succ n => rw [mul_comm _ PowerSeries.X, PowerSeries.coeff_succ_X_mul, coeff_indexPolynomialSeries];
              simp [Nat.cast_succ]

noncomputable def oneColorFactor (R : Type*) [Ring R] (k : ℕ) : PowerSeries R :=
  geometric R ^ k * (1 - PowerSeries.X ^ k)

theorem polynomial_digit_step_rising {R : Type*} [Field R] [CharZero R]
    (k d j : ℕ) (hd : d < k) :
    sectionSeries k d (indexPolynomialSeries (risingPolynomial R j) * oneColorFactor R k) =
      indexPolynomialSeries (backwardDifference
        ((binomialPolynomial R k * translatedRising R k j).comp (digitArgument R k d))) := by
  let B := (binomialPolynomial R k * translatedRising R k j).comp (digitArgument R k d)
  have hB : B.eval (-1 : R) = 0 := by
    unfold B digitArgument
    rw [eval_comp, eval_mul, eval_add, eval_mul, eval_C, eval_X, eval_C,
      show (k : R) * -1 + (d : R) = (d : R) - (k : R) by ring,
      binomialPolynomial_eval_negative_digit k d hd, zero_mul]
  rw [indexPolynomialSeries_backwardDifference B hB]
  have hk : k ≠ 0 := by omega
  rw [oneColorFactor, ← mul_assoc, ← show PowerSeries.expand (R := R) k hk (1 - PowerSeries.X) =
      1 - PowerSeries.X ^ k by rw [map_sub, map_one, PowerSeries.expand_X],
    section_expand_factor k d hk hd]
  congr 1
  ext n
  simp only [coeff_sectionSeries, coeff_indexPolynomialSeries, B, digitArgument, eval_comp,
    eval_add, eval_mul, eval_C, eval_X]
  rw [risingPolynomial_series, mul_assoc, ← pow_add, show j + 1 + k = k + j + 1 by omega,
    PowerSeries.coeff_C_mul, coeff_geometric_pow_succ]
  have hh := congrArg (fun P : Polynomial R => P.eval ((k * n + d : ℕ) : R))
    (binomial_mul_translated (R := R) k j)
  rw [show (k : R) * (n : R) + (d : R) = (↑(k * n + d) : R) by push_cast; rfl,
    binomialPolynomial_eval_nat]
  simp only [eval_mul, eval_C, binomialPolynomial_eval_nat] at hh
  simpa only [Nat.cast_add, Nat.cast_mul] using hh.symm

/-- Linearity of the section permits the transition to be applied to an
arbitrary finite rising-product expansion. -/
theorem polynomial_digit_step {R : Type*} [Field R] [CharZero R]
    (k d N : ℕ) (hd : d < k) (a : ℕ → R) :
    sectionSeries k d (indexPolynomialSeries
      (∑ j ∈ Finset.range N, C (a j) * risingPolynomial R j) * oneColorFactor R k) =
      indexPolynomialSeries (backwardDifference
        ((binomialPolynomial R k * (∑ j ∈ Finset.range N, C (a j) * translatedRising R k j)).comp
          (digitArgument R k d))) := by
  induction N with
  | zero =>
    simp only [Finset.sum_range_zero, map_zero, zero_mul, mul_zero, zero_comp,
      backwardDifference, sub_self]
    ext n
    simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, map_add, add_mul]
    have hadd (F G : PowerSeries R) : sectionSeries k d (F + G) =
        sectionSeries k d F + sectionSeries k d G := by ext n; simp
    rw [hadd, ih, ← smul_eq_C_mul, map_smul, smul_mul_assoc]
    have hsmul (F : PowerSeries R) : sectionSeries k d (a N • F) =
        a N • sectionSeries k d F := by ext n; simp
    rw [hsmul, polynomial_digit_step_rising k d N hd, ← map_smul, smul_eq_C_mul, ← map_add]
    congr 1
    simp only [mul_add, add_comp, backwardDifference, mul_comp, C_comp]
    ring

theorem oneColor_section_source {R : Type*} [CommRing R] (k d : ℕ) (hk : 2 ≤ k)
    (hd : d < k) (F : PowerSeries R) :
    sectionSeries k d (F * sourceSeries R k hk 1) =
      sectionSeries k d (F * oneColorFactor R k) * sourceSeries R k hk 1 := by
  let H := sourceSeries R k hk 1
  let Y := geometric R
  let X : PowerSeries R := PowerSeries.X
  have hk0 : k ≠ 0 := by omega
  have hpower : (1 - X) ^ (k - 1) * H =
      (digitPolynomial R k : PowerSeries R) * PowerSeries.expand k hk0 H := by
    simpa only [X, mul_one, pow_one] using (source_mahler (R := R) k hk 1)
  have hfactor : oneColorFactor R k = Y ^ (k - 1) * (digitPolynomial R k : PowerSeries R) := by
    rw [oneColorFactor, ← show PowerSeries.expand (R := R) k hk0 (1 - X) =
      (1 - PowerSeries.X ^ k) by simp [X, PowerSeries.expand_X], expand_base k hk0]
    rw [show k = k - 1 + 1 by omega] at ⊢
    simp only [pow_succ, mul_assoc, Y, Nat.add_sub_cancel]
    rw [show geometric R * ((digitPolynomial R (k - 1 + 1) : PowerSeries R) * (1 - PowerSeries.X)) =
      ((digitPolynomial R (k - 1 + 1) : PowerSeries R) * (geometric R * (1 - PowerSeries.X))) by ring,
      mul_comm (geometric R), geometric_mul_base, mul_one]
  have hH : H = oneColorFactor R k * PowerSeries.expand k hk0 H := by
    rw [hfactor, mul_assoc, ← hpower, ← mul_assoc, ← mul_pow, mul_comm Y, geometric_mul_base,
      one_pow, one_mul]
  change sectionSeries k d (F * H) = _
  conv_lhs => rw [hH, ← mul_assoc]
  exact section_expand_factor k d hk0 hd _ _

end CompositePartitions
