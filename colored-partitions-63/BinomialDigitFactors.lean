module

public import PolynomialDigitSections
public import Mathlib.Data.Nat.Factorial.BigOperators

@[expose] public section

namespace CompositePartitions

open Polynomial

theorem risingPolynomial_comp_product {R : Type*} [CommSemiring R]
    (j : ℕ) (P : Polynomial R) : (risingPolynomial R j).comp P =
      ∏ i ∈ Finset.range j, (P + C ((i + 1 : ℕ) : R)) := by
  induction j with
  | zero => simp [risingPolynomial]
  | succ j ih =>
    rw [Finset.prod_range_succ, ← ih]
    simp [risingPolynomial, ascPochhammer_succ_right, mul_comp, add_comp, Nat.cast_succ,
      add_assoc, add_comm (1 : Polynomial R) (j : Polynomial R)]

private theorem rotated_binomial_factors {R : Type*} [CommSemiring R]
    (z : R) {k d : ℕ} (hd : d < k) :
    (∏ i ∈ Finset.range k, (z + ((d + i + 1 : ℕ) : R))) =
      (z + (k : R)) * ∏ i ∈ Finset.range (k - 1),
        (z + ((i + 1 + (if i < d then k else 0) : ℕ) : R)) := by
  let r := k - d - 1
  have hk : r + 1 + d = k := by dsimp [r]; omega
  have hk' : d + r = k - 1 := by dsimp [r]; omega
  let f (i : ℕ) := z + ((d + i + 1 : ℕ) : R)
  let h (i : ℕ) := z + ((k + i + 1 : ℕ) : R)
  let g (i : ℕ) := z + ((i + 1 + (if i < d then k else 0) : ℕ) : R)
  have hf : (∏ i ∈ Finset.range k, f i) =
      (∏ i ∈ Finset.range r, f i) * (z + (k : R)) * ∏ i ∈ Finset.range d, h i := by
    calc
      _ = (∏ i ∈ Finset.range (r + 1), f i) *
          ∏ i ∈ Finset.range d, f (r + 1 + i) := by rw [← Finset.prod_range_add, hk]
      _ = _ := by
        rw [Finset.prod_range_succ, show f r = z + (k : R) by
          dsimp [f]; rw [show d + r + 1 = k by omega]]
        congr 1
        apply Finset.prod_congr rfl
        intro i _
        dsimp [f, h]
        rw [show d + (r + 1 + i) + 1 = k + i + 1 by omega]
  have hg : (∏ i ∈ Finset.range (k - 1), g i) =
      (∏ i ∈ Finset.range d, h i) * ∏ i ∈ Finset.range r, f i := by
    calc
      _ = (∏ i ∈ Finset.range d, g i) * ∏ i ∈ Finset.range r, g (d + i) := by
        rw [← Finset.prod_range_add, hk']
      _ = _ := by
        congr 1
        · apply Finset.prod_congr rfl
          intro i hi
          simp only [g, h, if_pos (Finset.mem_range.mp hi)]
          rw [show i + 1 + k = k + i + 1 by omega]
        · apply Finset.prod_congr rfl
          intro i _
          simp only [g, f, if_neg (by omega : ¬ d + i < d), Nat.add_zero]
  change (∏ i ∈ Finset.range k, f i) = (z + (k : R)) * ∏ i ∈ Finset.range (k - 1), g i
  rw [hf, hg]
  ac_rfl

/-- The product of the unit factors after extracting the unique factor whose
numerator is a multiple of the base. The ratio is indexed by the nonzero residue. -/
noncomputable def digitUnitPolynomial (R : Type*) [CommSemiring R] (k d : ℕ)
    (ratio : ℕ → R) : Polynomial R :=
  ∏ i ∈ Finset.range (k - 1),
    (1 + C (ratio (i + 1)) * (Polynomial.X + C (if i < d then 1 else 0)))

theorem binomialPolynomial_digit_factor {R : Type*} [Field R] [CharZero R]
    (k d : ℕ) (hd : d < k) :
    (binomialPolynomial R k).comp (digitArgument R k d) =
      (Polynomial.X + 1) * digitUnitPolynomial R k d (fun r => (k : R) / r) := by
  let z : Polynomial R := C (k : R) * Polynomial.X
  let A := digitUnitPolynomial R k d (fun r => (k : R) / r)
  let f (i : ℕ) : Polynomial R :=
    z + C ((i + 1 + (if i < d then k else 0) : ℕ) : R)
  have hraw : (binomialPolynomial R k).comp (digitArgument R k d) =
      C ((k.factorial : R)⁻¹) * ((z + C (k : R)) * ∏ i ∈ Finset.range (k - 1), f i) := by
    rw [binomialPolynomial, mul_comp, C_comp, risingPolynomial_comp_product]
    have h := rotated_binomial_factors z hd
    simp only [← C_eq_natCast] at h
    simp only [digitArgument, z, f] at h ⊢
    simp only [Nat.cast_add, Nat.cast_one, C_add, C_1, add_assoc]
    simp only [Nat.cast_add, Nat.cast_one, C_add, C_1, add_assoc] at h
    rw [h]
  have hprod : (∏ i ∈ Finset.range (k - 1), f i) = C (((k - 1).factorial : ℕ) : R) * A := by
    have he (i : ℕ) : f i = C ((i + 1 : ℕ) : R) *
        (1 + C ((k : R) / ((i + 1 : ℕ) : R)) *
          (Polynomial.X + C (if i < d then 1 else 0))) := by
      have hi : ((i + 1 : ℕ) : R) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
      have hcancel : ((i + 1 : ℕ) : R) * ((k : R) / ((i + 1 : ℕ) : R)) = k := by
        field_simp
      unfold f z
      rw [mul_add, mul_one, ← mul_assoc, ← C_mul, hcancel, mul_add, ← C_mul]
      rw [Nat.cast_add, C_add]
      by_cases h : i < d
      · simp only [h, if_true, mul_one]; ring
      · simp only [h, if_false, Nat.cast_zero, mul_zero, C_0]; ring
    have hfac : (∏ i ∈ Finset.range (k - 1), C ((i + 1 : ℕ) : R)) =
        C (((k - 1).factorial : ℕ) : R) := by
      rw [← map_prod]
      congr 1
      exact (map_prod (Nat.castRingHom R) (fun i : ℕ => i + 1) (Finset.range (k - 1))).symm.trans
        (congrArg (Nat.castRingHom R) (Finset.prod_range_add_one_eq_factorial (k - 1)))
    simp_rw [he]
    rw [Finset.prod_mul_distrib, hfac]
    rfl
  have hk : 0 < k := Nat.zero_lt_of_lt hd
  have hkfac : k.factorial = k * (k - 1).factorial := by
    have h := Nat.factorial_succ (k - 1)
    rwa [Nat.sub_add_cancel (by omega)] at h
  have hC : C (k : R) * C (((k - 1).factorial : ℕ) : R) = C (k.factorial : R) := by
    rw [← C_mul, ← Nat.cast_mul, ← hkfac]
  rw [hraw, hprod]
  change C ((k.factorial : R)⁻¹) * ((z + C (k : R)) * (C (((k - 1).factorial : ℕ) : R) * A)) = _
  rw [show z + C (k : R) = C (k : R) * (Polynomial.X + 1) by simp [z, mul_add]]
  calc
    _ = (C ((k.factorial : R)⁻¹) * (C (k : R) * C (((k - 1).factorial : ℕ) : R))) *
        ((Polynomial.X + 1) * A) := by ring
    _ = _ := by
      rw [hC, ← C_mul, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero k), C_1, one_mul]

end CompositePartitions
