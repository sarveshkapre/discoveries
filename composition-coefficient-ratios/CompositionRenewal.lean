module

public import CompositionKernels

@[expose] public section

namespace CompositionRatios

open Finset PowerSeries

noncomputable section

private theorem monomial_as_product (d : ℕ) (c : ℝ) :
    monomial d c = C c * X^d := by
  ext n
  rw [coeff_monomial, coeff_C_mul_X_pow]

theorem weight_step (p q : ℝ) (k m : ℕ) :
    weight p q (k+1) (m+3) = p*weight p q k (m+1) + q*weight p q k m := by
  simp only [← coeff_steps_pow]
  rw [pow_succ', steps, add_mul, map_add, monomial_as_product, monomial_as_product,
    mul_assoc, mul_assoc, coeff_C_mul, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow_mul']
  simp [show 2 ≤ m+3 by omega, show 3 ≤ m+3 by omega, show m+3-2 = m+1 by omega]

def renewal (p q : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (n+1), weight p q k n

theorem renewal_extend (p q : ℝ) (n m : ℕ) (hm : n/2+1 ≤ m) :
    renewal p q n = ∑ k ∈ range m, weight p q k n := by
  have hsmall (l : ℕ) (hl : n/2+1 ≤ l) :
      (∑ k ∈ range (n/2+1), weight p q k n) = ∑ k ∈ range l, weight p q k n := by
    apply sum_subset (range_mono hl)
    intro k _ h
    have hkn : ¬ k < n/2+1 := fun hn => h (mem_range.mpr hn)
    exact weight_zero_left (by omega)
  exact (hsmall (n+1) (by omega)).symm.trans (hsmall m hm)

theorem renewal_step (p q : ℝ) (n : ℕ) :
    renewal p q (n+3) = p*renewal p q (n+1) + q*renewal p q n := by
  rw [renewal, sum_range_succ', weight_zero_right (show 3*0 < n+3 by omega), add_zero]
  simp_rw [weight_step, sum_add_distrib, ← Finset.mul_sum]
  rw [← renewal_extend p q (n+1) (n+3) (by omega),
    ← renewal_extend p q n (n+3) (by omega)]

@[simp] theorem renewal_zero (p q : ℝ) : renewal p q 0 = 1 := by
  norm_num [renewal, weight, binomial]

@[simp] theorem renewal_one (p q : ℝ) : renewal p q 1 = 0 := by
  norm_num [renewal, weight, binomial, sum_range_succ]

@[simp] theorem renewal_two (p q : ℝ) : renewal p q 2 = p := by
  norm_num [renewal, weight, binomial, sum_range_succ]

@[simp] theorem renewal_three (p q : ℝ) : renewal p q 3 = q := by
  rw [renewal_step p q 0]
  simp

@[simp] theorem renewal_four (p q : ℝ) : renewal p q 4 = p^2 := by
  rw [renewal_step p q 1]
  simp [pow_two]

theorem renewal_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (n : ℕ) :
    0 ≤ renewal p q n :=
  sum_nonneg fun k _ => weight_nonneg hp hq k n

theorem renewal_le_one {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q=1) (n : ℕ) :
    renewal p q n ≤ 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | n
    · simp
    · simp
    · change renewal p q 2 ≤ 1
      rw [renewal_two]
      linarith
    · rw [renewal_step]
      calc
        _ ≤ p*1+q*1 :=
          add_le_add (mul_le_mul_of_nonneg_left (ih (n+1) (by omega)) hp)
            (mul_le_mul_of_nonneg_left (ih n (by omega)) hq)
        _ = 1 := by simpa only [mul_one] using hpq

def lowerMass (p q : ℝ) : ℝ := min p (min q (p^2))

theorem lowerMass_pos {p q : ℝ} (hp : 0 < p) (hq : 0 < q) : 0 < lowerMass p q := by
  exact lt_min hp (lt_min hq (pow_pos hp 2))

theorem renewal_ge {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q=1)
    (n : ℕ) (hn : 2 ≤ n) : lowerMass p q ≤ renewal p q n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | _ | _ | n
    · omega
    · omega
    · rw [renewal_two]
      exact min_le_left _ _
    · rw [renewal_three]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [renewal_four]
      exact (min_le_right _ _).trans (min_le_right _ _)
    · rw [show n+1+1+1+1+1 = (n+2)+3 by omega, renewal_step]
      calc
        lowerMass p q = p*lowerMass p q + q*lowerMass p q := by rw [← add_mul, hpq, one_mul]
        _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (ih (n+2+1) (by omega) (by omega)) hp)
          (mul_le_mul_of_nonneg_left (ih (n+2) (by omega) (by omega)) hq)

end
end CompositionRatios
