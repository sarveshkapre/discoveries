import A225132Root

namespace InverseThueMorse

open Finset PowerSeries

noncomputable section

def geom : ℝ⟦X⟧ := mk 1
def input (r : ℝ) : ℝ⟦X⟧ := mk (term r)
def p (r : ℝ) : ℝ⟦X⟧ := mk fun j => (multiplier j : ℝ) * r^j
def q (r : ℝ) : ℝ⟦X⟧ := input r * geom
def adjusted (r : ℝ) : ℝ⟦X⟧ := p r * q r

theorem coeff_geom_mul (w : ℝ⟦X⟧) (n : ℕ) :
    coeff n (w * geom) = ∑ i ∈ range (n+1), coeff i w := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [geom]

theorem q_coeff (r : ℝ) (n : ℕ) :
    coeff n (q r) = ∑ i ∈ range (n+1), term r i := by
  rw [q, coeff_geom_mul]
  simp [input]

theorem q_coeff_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hr : evaluated r = 0) (n : ℕ) :
    |coeff n (q r)| ≤ r^(n+1)/(1-r) := by
  have hs := (term_summable hr0 hr1).sum_add_tsum_nat_add (n+1)
  change _ = evaluated r at hs
  rw [hr, ← q_coeff] at hs
  have heq : coeff n (q r) = -(∑' i : ℕ, term r (i+(n+1))) :=
    eq_neg_of_add_eq_zero_left hs
  rw [heq, abs_neg]
  exact tail_bound hr0 hr1 _

theorem multiplier_zero {j : ℕ} (hj : 3 < j) : multiplier j = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 4 := ⟨j-4, by omega⟩
  rfl

theorem coeff_p_mul (r : ℝ) (w : ℝ⟦X⟧) (n : ℕ) :
    coeff n (p r * w) =
      ∑ j ∈ range (min 3 n + 1), (multiplier j : ℝ) * r^j * coeff (n-j) w := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [p, coeff_mk]
  symm
  apply sum_subset
  · exact range_mono (Nat.succ_le_succ (min_le_right _ _))
  · intro j hj hj'
    have h := mem_range.mp hj
    have h' : min 3 n + 1 ≤ j := Nat.le_of_not_gt (fun h0 => hj' (mem_range.mpr h0))
    rw [multiplier_zero (show 3 < j by omega), Rat.cast_zero, zero_mul, zero_mul]

private theorem coeff_p_input (r : ℝ) (n : ℕ) :
    coeff n (p r * input r) = (productCoeff n : ℝ) * r^n := by
  rw [coeff_p_mul, productCoeff, Rat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro j hj
  have h : j ≤ n := by
    have := mem_range.mp hj
    omega
  simp only [input, coeff_mk, term, Rat.cast_mul, Rat.cast_intCast]
  have hpow : r^n = r^j * r^(n-j) := by rw [← pow_add, Nat.add_sub_of_le h]
  conv_rhs => rw [hpow]
  ring

theorem adjusted_coeff (r : ℝ) (n : ℕ) :
    coeff n (adjusted r) = ∑ i ∈ range (n+1), (productCoeff i : ℝ) * r^i := by
  rw [adjusted, q, ← mul_assoc, coeff_geom_mul]
  exact sum_congr rfl fun i _ => coeff_p_input r i

private theorem between_mul_endpoints {a x lo hi : ℝ} (hl : lo ≤ x) (hh : x ≤ hi) :
    min (a*lo) (a*hi) ≤ a*x ∧ a*x ≤ max (a*lo) (a*hi) := by
  by_cases ha : 0 ≤ a
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl ha),
      (mul_le_mul_of_nonneg_left hh ha).trans (le_max_right _ _)⟩
  · have ha' := le_of_not_ge ha
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hh ha'),
      (mul_le_mul_of_nonpos_left hl ha').trans (le_max_left _ _)⟩

theorem adjusted_coeff_interval {r : ℝ} (hl : (left : ℝ) ≤ r)
    (hh : r ≤ (right : ℝ)) (n : ℕ) :
    |coeff n (adjusted r)| ≤ (max |lower n| |upper n| : ℚ) := by
  have h0 : (0 : ℝ) ≤ (left : ℝ) := by exact_mod_cast endpoints.1.le
  have hb (i : ℕ) := between_mul_endpoints (a := (productCoeff i : ℝ))
    (pow_le_pow_left₀ h0 hl i) (pow_le_pow_left₀ (h0.trans hl) hh i)
  have hlow : (lower n : ℝ) ≤ coeff n (adjusted r) := by
    rw [adjusted_coeff]
    simp only [lower, Rat.cast_sum, Rat.cast_min, Rat.cast_mul, Rat.cast_pow]
    exact sum_le_sum fun i _ => (hb i).1
  have hupp : coeff n (adjusted r) ≤ (upper n : ℝ) := by
    rw [adjusted_coeff]
    simp only [upper, Rat.cast_sum, Rat.cast_max, Rat.cast_mul, Rat.cast_pow]
    exact sum_le_sum fun i _ => (hb i).2
  push_cast
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (lower n : ℝ), le_max_left |(lower n : ℝ)| |(upper n : ℝ)|]
  · exact hupp.trans ((le_abs_self _).trans (le_max_right _ _))

end
end InverseThueMorse
