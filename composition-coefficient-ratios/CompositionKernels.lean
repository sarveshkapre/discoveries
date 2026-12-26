module

public import Mathlib

@[expose] public section

namespace CompositionRatios

open Finset PowerSeries

noncomputable section

/-- Binomial weights with success probability q and failure probability p. -/
def binomial (p q : ℝ) (k d : ℕ) : ℝ :=
  (k.choose d : ℝ) * p^(k-d) * q^d

/-- The probability that k steps of sizes two and three have total length m. -/
def weight (p q : ℝ) (k m : ℕ) : ℝ :=
  if 2*k ≤ m then binomial p q k (m-2*k) else 0

def steps (p q : ℝ) : ℝ⟦X⟧ :=
  monomial 2 p + monomial 3 q

theorem binomial_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (k d : ℕ) :
    0 ≤ binomial p q k d := by unfold binomial; positivity

theorem binomial_zero {p q : ℝ} {k d : ℕ} (hd : k < d) :
    binomial p q k d = 0 := by simp [binomial, Nat.choose_eq_zero_of_lt hd]

theorem binomial_mass {p q : ℝ} (hpq : p+q=1) (k : ℕ) :
    (∑ d ∈ range (k+1), binomial p q k d) = 1 := by
  calc
    _ = (q+p)^k := by
      rw [add_pow]
      exact sum_congr rfl fun d _ => by unfold binomial; ring
    _ = 1 := by rw [add_comm, hpq, one_pow]

theorem binomial_le_one {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q=1) (k d : ℕ) :
    binomial p q k d ≤ 1 := by
  by_cases hd : d ≤ k
  · rw [← binomial_mass hpq k]
    exact single_le_sum (f := binomial p q k) (fun _ _ => binomial_nonneg hp hq _ _)
      (mem_range.mpr (Nat.lt_succ_iff.mpr hd))
  · simp [binomial_zero (by omega : k < d)]

theorem weight_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (k m : ℕ) :
    0 ≤ weight p q k m := by
  unfold weight
  split
  · exact binomial_nonneg hp hq _ _
  · rfl

theorem weight_le_one {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p+q=1) (k m : ℕ) :
    weight p q k m ≤ 1 := by
  unfold weight
  split
  · exact binomial_le_one hp hq hpq _ _
  · norm_num

theorem weight_zero_left {p q : ℝ} {k m : ℕ} (hm : m < 2*k) :
    weight p q k m = 0 := by simp [weight, Nat.not_le.mpr hm]

theorem weight_zero_right {p q : ℝ} {k m : ℕ} (hm : 3*k < m) :
    weight p q k m = 0 := by
  simp [weight, show 2*k ≤ m by omega, binomial_zero (show k < m-2*k by omega)]

theorem weight_at {p q : ℝ} {k m : ℕ} (hm : 2*k ≤ m) :
    weight p q k m = binomial p q k (m-2*k) := by simp [weight, hm]

theorem neighbor {p q : ℝ} {k d : ℕ} (hd : d < k) :
    ((d:ℝ)+1)*p * binomial p q k (d+1) =
      ((k:ℝ)-d)*q * binomial p q k d := by
  have hc : (k.choose (d+1) : ℝ)*((d:ℝ)+1) =
      (k.choose d : ℝ)*((k:ℝ)-d) := by
    rw [← Nat.cast_sub hd.le]
    exact_mod_cast Nat.choose_succ_right_eq k d
  unfold binomial
  rw [show k-d=(k-(d+1))+1 by omega, pow_succ p, pow_succ q]
  linear_combination (p^(k-(d+1))*q^d*p*q)*hc

theorem coeff_steps_pow (p q : ℝ) (k m : ℕ) :
    coeff m (steps p q ^ k) = weight p q k m := by
  unfold steps
  rw [add_comm, (Commute.all _ _).add_pow', map_sum,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [map_nsmul, monomial_pow, monomial_mul_monomial, coeff_monomial]
  simp only [nsmul_eq_mul]
  have hterm (i : ℕ) (hi : i ∈ range (k+1)) : i*3+(k-i)*2=2*k+i := by
    have := mem_range.mp hi
    omega
  by_cases h : 2*k ≤ m ∧ m ≤ 3*k
  · rw [sum_eq_single (m-2*k)]
    · have hmem : m-2*k ∈ range (k+1) := mem_range.mpr (by have := h.2; omega)
      rw [hterm _ hmem, if_pos (by have := h.1; omega), weight_at h.1]
      unfold binomial
      ring
    · intro i hi hne
      rw [hterm i hi, if_neg (by omega), mul_zero]
    · intro hn
      exact (hn (mem_range.mpr (by have := h.2; omega))).elim
  · have hz : weight p q k m = 0 := by
      by_cases hl : m < 2*k
      · exact weight_zero_left hl
      · exact weight_zero_right (by omega)
    rw [hz]
    apply sum_eq_zero
    intro i hi
    rw [hterm i hi, if_neg (by have := mem_range.mp hi; omega), mul_zero]

end
end CompositionRatios
