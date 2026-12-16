import ScalingIdentities

namespace PathWordArithmetic

open Finset BalaShiftedBinomial
open DeBruijnTernary.PrimeLocal
open scoped Nat

private theorem choose_top_product {N k : ℕ} (hk : 0 < k) :
    (N.choose k : ℚ) =
      (N : ℚ) / (k : ℚ) * ((-1 : ℚ) ^ (k - 1) * quotientProduct k (-(N : ℚ))) := by
  by_cases hNk : k ≤ N
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have hN : 0 < N := by omega
    have hm := Nat.add_one_mul_choose_eq (N - 1) j
    rw [show N - 1 + 1 = N by omega] at hm
    have hc : (N.choose (j + 1) : ℚ) =
        (N : ℚ) / (j + 1 : ℕ) * ((N - 1).choose j : ℚ) := by
      have hq : (N : ℚ) * ((N - 1).choose j : ℚ) =
          (N.choose (j + 1) : ℚ) * (j + 1 : ℕ) := by exact_mod_cast hm
      have hj : ((j + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      rw [div_mul_eq_mul_div]
      exact (eq_div_iff hj).mpr hq.symm
    have hdesc := descPochhammer_eval_eq_descFactorial ℚ (N - 1) j
    rw [descPochhammer_eval_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul] at hdesc
    have hj : (j ! : ℚ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have hinner : ((N - 1).choose j : ℚ) =
        (∏ i ∈ range j, (((N - 1 : ℕ) : ℚ) - (i : ℚ))) / (j ! : ℚ) := by
      apply (eq_div_iff hj).2
      linarith
    have hsign : (-1 : ℚ)^j = ∏ _ ∈ range j, (-1 : ℚ) := by rw [prod_const, card_range]
    rw [hc, hinner, Nat.factorial_eq_prod_range_add_one, Nat.cast_prod, ← prod_div_distrib]
    congr 1
    rw [Nat.succ_sub_one, hsign, quotientProduct, prod_range_succ']
    simp only [Nat.cast_zero, div_zero, add_zero, mul_one]
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i hi
    have hi₁ : ((i + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    field_simp
    push_cast
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp only [Nat.cast_zero]
    by_cases hN : N = 0
    · simp [hN]
    · have hzero : quotientProduct k (-(N : ℚ)) = 0 := by
        unfold quotientProduct
        apply prod_eq_zero (mem_range.mpr (by omega : N < k))
        have hnq : (N : ℚ) ≠ 0 := by exact_mod_cast hN
        rw [neg_div, div_self hnq, add_neg_cancel]
      rw [hzero, mul_zero, mul_zero]

/-- A top-argument factorization that also captures excess divisibility of the top. -/
theorem choose_scale_through_top {p N k : ℕ} (hp : 0 < p) (hodd : Odd p) (hk : 0 < k) :
    ((p * N).choose (p * k) : ℚ) =
      (N.choose k : ℚ) * unitProduct p (p * k) (-((p * N : ℕ) : ℚ)) := by
  have hpk : 0 < p * k := Nat.mul_pos hp hk
  have hsign : (-1 : ℚ) ^ (p * k - 1) = (-1 : ℚ) ^ (k - 1) := by
    have hmul : p * k - 1 = p * (k - 1) + (p - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      have hle : p ≤ p * k := by simpa using Nat.mul_le_mul_left p hk
      omega
    have heven : Even (p - 1) := by
      obtain ⟨j, hj⟩ := hodd
      exact ⟨j, by omega⟩
    rw [hmul, pow_add, pow_mul, hodd.neg_one_pow, heven.neg_one_pow, mul_one]
  rw [choose_top_product hpk, choose_top_product hk, hsign,
    show -((p * N : ℕ) : ℚ) = (p : ℚ) * -(N : ℚ) by push_cast; ring,
    product_scale (p := p) hp, Nat.cast_mul, scale_div hp (N : ℚ) k]
  ring

variable {p : ℕ} [Fact p.Prime]

private theorem valuation_sum_precision {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : padicValNat p a ≤ padicValNat p b) :
    min ((padicValNat p (a + b) : ℤ) + 2 * padicValNat p b)
      (2 * (padicValNat p (a + b) : ℤ) + padicValNat p b) =
      (padicValNat p (a + b) : ℤ) + padicValNat p a + padicValNat p b := by
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha.ne'
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
  have hsumQ : (a : ℚ) + (b : ℚ) ≠ 0 := by positivity
  have hmin := padicValRat.min_le_padicValRat_add (p := p) hsumQ
  rw [← Nat.cast_add, padicValRat.of_nat, padicValRat.of_nat, padicValRat.of_nat] at hmin
  by_cases ht : padicValNat p a = padicValNat p b
  · rw [ht, min_self] at hmin
    rw [min_eq_left (by omega), ht]
    ring
  · have hlt : padicValRat p (a : ℚ) < padicValRat p (b : ℚ) := by
      rw [padicValRat.of_nat, padicValRat.of_nat]
      omega
    have he := padicValRat.add_eq_of_lt (p := p) hsumQ haQ hbQ hlt
    rw [← Nat.cast_add, padicValRat.of_nat, padicValRat.of_nat] at he
    rw [he, min_eq_right (by omega)]
    ring

private theorem choose_scaled_factor_of_le (hp5 : 5 ≤ p) {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hab : padicValNat p a ≤ padicValNat p b) :
    ∃ factor : ℚ,
      ((p * (a + b)).choose (p * b) : ℚ) = ((a + b).choose b : ℚ) * factor ∧
      valGE p ((padicValNat p (p * (a + b)) : ℤ) +
        padicValNat p (p * a) + padicValNat p (p * b)) (factor - 1) := by
  have hp := Fact.out (p := p.Prime)
  have hodd := hp.odd_of_ne_two (by omega)
  let total := p * (a + b)
  let length := p * b
  refine ⟨unitProduct p length (-(total : ℚ)), choose_scale_through_top hp.pos hodd hb, ?_⟩
  have htotal : total ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hp.pos (by omega))
  have hlength : length ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hp.pos hb)
  have htD : 0 < padicValNat p total :=
    one_le_padicValNat_of_dvd htotal (dvd_mul_right p _)
  have hlD : 0 < padicValNat p length :=
    one_le_padicValNat_of_dvd hlength (dvd_mul_right p _)
  have hval : valGE p (padicValNat p total : ℤ) (-(total : ℚ)) := by
    apply valGE_neg
    right
    rw [padicValRat.of_nat]
  have hw := unit_product_bound hlD htD hp5 (pow_padicValNat_dvd (n := length)) hval
  have heq : (padicValNat p total : ℤ) + padicValNat p (p * a) + padicValNat p length =
      min ((padicValNat p total : ℤ) + 2 * padicValNat p length)
        (2 * (padicValNat p total : ℤ) + padicValNat p length) := by
    have he := valuation_sum_precision (p := p) (Nat.mul_pos hp.pos ha) (Nat.mul_pos hp.pos hb)
      (by rw [padicValNat.mul hp.ne_zero ha.ne', padicValNat.mul hp.ne_zero hb.ne']; omega)
    rw [← Nat.mul_add] at he
    exact he.symm
  rw [heq]
  exact hw

/-- Relative Jacobsthal precision for all positive-prime-scaled binomials. -/
theorem choose_scaled_factor (hp5 : 5 ≤ p) (a b : ℕ) :
    ∃ factor : ℚ,
      ((p * (a + b)).choose (p * a) : ℚ) = ((a + b).choose a : ℚ) * factor ∧
      valGE p ((padicValNat p (p * (a + b)) : ℤ) +
        padicValNat p (p * a) + padicValNat p (p * b)) (factor - 1) := by
  by_cases ha : 0 < a
  · by_cases hb : 0 < b
    · by_cases hab : padicValNat p a ≤ padicValNat p b
      · obtain ⟨factor, he, hv⟩ := choose_scaled_factor_of_le hp5 ha hb hab
        refine ⟨factor, ?_, hv⟩
        rw [Nat.choose_symm_of_eq_add (Nat.mul_add p a b), Nat.choose_symm_add]
        exact he
      · obtain ⟨factor, he, hv⟩ := choose_scaled_factor_of_le hp5 hb ha (by omega)
        simpa only [add_comm b a, add_assoc, add_comm (padicValNat p (p * b) : ℤ) _] using
          (show ∃ factor : ℚ,
            ((p * (b + a)).choose (p * a) : ℚ) = ((b + a).choose a : ℚ) * factor ∧
            valGE p ((padicValNat p (p * (b + a)) : ℤ) + padicValNat p (p * b) +
              padicValNat p (p * a)) (factor - 1) from ⟨factor, he, hv⟩)
    · have hb0 : b = 0 := by omega
      refine ⟨1, by simp [hb0], ?_⟩
      rw [sub_self]
      exact valGE_zero _ _
  · have ha0 : a = 0 := by omega
    refine ⟨1, by simp [ha0], ?_⟩
    rw [sub_self]
    exact valGE_zero _ _

end PathWordArithmetic

#print axioms PathWordArithmetic.choose_scale_through_top
#print axioms PathWordArithmetic.choose_scaled_factor
