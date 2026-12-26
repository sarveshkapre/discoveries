module

public import Source

@[expose] public section

namespace CompositePartitions

open PowerSeries

/-- Retain the coefficients at indices ending in a specified digit. -/
noncomputable def sectionSeries {R : Type*} [Semiring R] (k d : ℕ) (F : PowerSeries R) : PowerSeries R :=
  mk (fun n => coeff (k * n + d) F)

@[simp] theorem coeff_sectionSeries {R : Type*} [Semiring R]
    (k d : ℕ) (F : PowerSeries R) (n : ℕ) :
    coeff n (sectionSeries k d F) = coeff (k * n + d) F := by rw [sectionSeries, coeff_mk]

theorem section_expand_factor {R : Type*} [CommRing R] (k d : ℕ) (hk : k ≠ 0)
    (hd : d < k) (F G : PowerSeries R) :
    sectionSeries k d (F * expand k hk G) = sectionSeries k d F * G := by
  ext n
  simpa only [sectionSeries, coeff_mk] using section_mul_expand k d hk hd F G n

theorem section_comp {R : Type*} [Semiring R] (p u d e : ℕ) (F : PowerSeries R) :
    sectionSeries u e (sectionSeries p d F) = sectionSeries (p * u) (p * e + d) F := by
  ext n
  simp only [coeff_sectionSeries]
  rw [show p * (u * n + e) + d = (p * u) * n + (p * e + d) by ring]

theorem section_coe {R : Type*} [CommRing R] (k d D : ℕ) (hk : k ≠ 0)
    (P : Polynomial R) (hP : P.natDegree ≤ k * D) :
    sectionSeries k d (P : PowerSeries R) =
      (transition k d D 1 P : PowerSeries R) := by
  ext n
  simp only [coeff_sectionSeries, Polynomial.coeff_coe]
  rw [transition_coeff_of_degree k d D hk 1 P (by simpa using hP), mul_one]

/-- A numerator of bounded degree over a power of the geometric denominator. -/
def HasDenominator {R : Type*} [CommRing R] (D : ℕ) (F : PowerSeries R) : Prop :=
  ∃ P : Polynomial R, P.natDegree ≤ D ∧ F = (P : PowerSeries R) * geometric R ^ D

theorem base_pow_cancel_geometric {R : Type*} [CommRing R] (a b : ℕ) :
    (1 - X) ^ a * geometric R ^ (a + b) = geometric R ^ b := by
  rw [pow_add, ← mul_assoc, ← mul_pow, geometric_mul_base, one_pow, one_mul]

theorem hasDenominator_mono {R : Type*} [CommRing R] {d D : ℕ} (h : d ≤ D)
    {F : PowerSeries R} (hF : HasDenominator d F) : HasDenominator D F := by
  obtain ⟨P, hP, rfl⟩ := hF
  refine ⟨P * (1 - Polynomial.X) ^ (D - d), ?_, ?_⟩
  · have hdeg : (1 - Polynomial.X : Polynomial R).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le _ _).trans (by simp [Polynomial.natDegree_X_le])
    have hb := Polynomial.natDegree_pow_le_of_le (D - d) hdeg
    exact (Polynomial.natDegree_mul_le_of_le hP hb).trans (by omega)
  · simp only [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_X, mul_assoc]
    have hcancel := base_pow_cancel_geometric (R := R) (D - d) d
    rw [Nat.sub_add_cancel h] at hcancel
    rw [hcancel]

theorem digit_degree_le (R : Type*) [Semiring R] (k : ℕ) :
    (digitPolynomial R k).natDegree ≤ k - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  exact (Polynomial.natDegree_X_pow_le j).trans (by have := Finset.mem_range.mp hj; omega)

theorem section_hasDenominator {R : Type*} [CommRing R] (k d D : ℕ) (hk : k ≠ 0)
    (hd : d < k) {F : PowerSeries R} (hF : HasDenominator D F) :
    HasDenominator D (sectionSeries k d F) := by
  obtain ⟨P, hP, rfl⟩ := hF
  let Q := P * digitPolynomial R k ^ D
  have hQ : Q.natDegree ≤ k * D := by
    have hh := Polynomial.natDegree_mul_le_of_le hP
      (Polynomial.natDegree_pow_le_of_le D (digit_degree_le R k))
    have he : D + D * (k - 1) = k * D := by
      rw [Nat.mul_comm D (k - 1)]
      exact (show D + (k - 1) * D = (1 + (k - 1)) * D by simp [add_mul]).trans
        (congrArg (· * D) (by omega))
    exact hh.trans_eq he
  refine ⟨transition k d D 1 Q, transition_degree _ _ _ _ _, ?_⟩
  have he : (P : PowerSeries R) * geometric R ^ D =
      (Q : PowerSeries R) * expand k hk (geometric R ^ D) := by
    conv_lhs => rw [geometric_split k hk]
    simp only [mul_pow, map_pow, Polynomial.coe_mul, Polynomial.coe_pow, Q, mul_assoc]
  rw [he, section_expand_factor k d hk hd, section_coe k d D hk Q hQ]

/-- The rational factor in the base-six Mahler equation at color parameter one. -/
noncomputable def rationalStep {R : Type*} [CommRing R] (F : PowerSeries R) : PowerSeries R :=
  sectionSeries 6 2 (F * ((digitPolynomial R 6 : PowerSeries R) * geometric R ^ 5))

theorem rationalStep_transition {R : Type*} [CommRing R] (D : ℕ)
    (P Q : Polynomial R) (hP : P.natDegree ≤ D) (hQ : Q.natDegree ≤ 5 * D)
    (hQeq : (1 - Polynomial.X) ^ 5 * Q = digitPolynomial R 6 ^ (D + 1)) :
    rationalStep ((P : PowerSeries R) * geometric R ^ D) =
      (transition 6 2 D Q P : PowerSeries R) * geometric R ^ D := by
  let Y := geometric R
  let A : PowerSeries R := digitPolynomial R 6
  let E := expand (R := R) 6 (by decide)
  have hQ' : (1 - X) ^ 5 * (Q : PowerSeries R) = A ^ (D + 1) := by
    simpa only [A, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_sub,
      Polynomial.coe_X, Polynomial.coe_one] using
      congrArg (fun p : Polynomial R => (p : PowerSeries R)) hQeq
  have hy : Y ^ D = A ^ D * E (Y ^ D) := by
    have h := congrArg (· ^ D) (geometric_split (R := R) 6 (by decide))
    simpa only [A, E, Y, mul_pow, map_pow] using h
  have hq : A ^ (D + 1) * Y ^ 5 = (Q : PowerSeries R) := by
    rw [← hQ', mul_right_comm, ← mul_pow, geometric_mul_base, one_pow, one_mul]
  have hprod : (P : PowerSeries R) * Y ^ D * (A * Y ^ 5) =
      ((P * Q : Polynomial R) : PowerSeries R) * E (Y ^ D) := by
    calc
      _ = (P : PowerSeries R) * (A ^ (D + 1) * Y ^ 5) * E (Y ^ D) := by
        conv_lhs => rw [hy]
        rw [pow_succ]
        ring
      _ = _ := by rw [hq, Polynomial.coe_mul]
  change sectionSeries 6 2 _ = _
  rw [hprod, section_expand_factor 6 2 (by decide) (by decide)]
  congr 1
  ext n
  simp only [coeff_sectionSeries, Polynomial.coeff_coe]
  exact (transition_coeff 6 2 D (by decide) Q P (by simpa using hQ) hP n).symm

/-- The rational step also acts correctly on the corresponding partition subsequence. -/
theorem section_source {R : Type*} [CommRing R] (F : PowerSeries R) :
    sectionSeries 6 2 (F * sourceSeries R 6 (by decide) 1) =
      rationalStep F * sourceSeries R 6 (by decide) 1 := by
  let H := sourceSeries R 6 (by decide) 1
  have hh : (1 - X) ^ 5 * H = (digitPolynomial R 6 : PowerSeries R) * expand 6 (by decide) H := by
    simpa only [show (6 - 1) * 1 = (5 : ℕ) by decide, pow_one] using
      (source_mahler (R := R) 6 (by decide) 1)
  have hh' : H = (digitPolynomial R 6 : PowerSeries R) * geometric R ^ 5 *
      expand 6 (by decide) H := by
    calc
      H = geometric R ^ 5 * ((1 - X) ^ 5 * H) := by
        rw [← mul_assoc, ← mul_pow, mul_comm (geometric R), geometric_mul_base,
          one_pow, one_mul]
      _ = _ := by rw [hh]; ring
  change sectionSeries 6 2 (F * H) = rationalStep F * H
  conv_lhs => rw [hh', ← mul_assoc]
  rw [section_expand_factor 6 2 (by decide) (by decide)]
  rfl

end CompositePartitions
