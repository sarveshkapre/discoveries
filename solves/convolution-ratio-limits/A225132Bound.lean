import A225132Series

namespace InverseThueMorse

open Finset PowerSeries

noncomputable section

theorem weighted_tail_point {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ (right : ℝ))
    (hr : evaluated r = 0) (n : ℕ) (hn : 16 ≤ n) :
    |coeff n (adjusted r)| * (weight : ℝ)^n ≤
      (∑ j ∈ range 4, |(multiplier j : ℝ)|) *
        ((right : ℝ) / (1-(right : ℝ))) * ((right : ℝ)*(weight : ℝ))^n := by
  have h1 : (right : ℝ) < 1 := by exact_mod_cast endpoints.2.2.2.2
  have hw : (0 : ℝ) ≤ (weight : ℝ) := by norm_num [weight]
  have hp : |coeff n (adjusted r)| ≤
      (∑ j ∈ range 4, |(multiplier j : ℝ)|) * (r^(n+1)/(1-r)) := by
    rw [adjusted, coeff_p_mul, show min 3 n + 1 = 4 by omega, sum_mul]
    refine (show |∑ j ∈ range 4, (multiplier j : ℝ) * r^j * coeff (n-j) (q r)| ≤
        ∑ j ∈ range 4, |(multiplier j : ℝ)| * r^j * |coeff (n-j) (q r)| by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr0 _)] using
        (norm_sum_le (range 4) (fun j => (multiplier j : ℝ) * r^j * coeff (n-j) (q r)))).trans ?_
    apply sum_le_sum
    intro j hj
    have hjn : j ≤ n := by have := mem_range.mp hj; omega
    calc
      _ ≤ |(multiplier j : ℝ)| * r^j * (r^(n-j+1)/(1-r)) := by
        exact mul_le_mul_of_nonneg_left (q_coeff_bound hr0 (hr1.trans_lt h1) hr _) (by positivity)
      _ = _ := by
        rw [← mul_div_assoc, mul_assoc |(multiplier j : ℝ)|, ← pow_add,
          show j + (n-j+1)=n+1 by omega, mul_div_assoc]
  have hrdiv : r / (1-r) ≤ (right : ℝ) / (1-(right : ℝ)) := by
    have := hr1.trans_lt h1
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith
  calc
    _ ≤ (∑ j ∈ range 4, |(multiplier j : ℝ)|) * (r^(n+1)/(1-r)) * (weight : ℝ)^n :=
      mul_le_mul_of_nonneg_right hp (pow_nonneg hw n)
    _ = (∑ j ∈ range 4, |(multiplier j : ℝ)|) * (r / (1-r)) * (r * (weight : ℝ))^n := by
      rw [pow_succ, mul_pow, mul_div_assoc]
      ring
    _ ≤ _ := by
      have hs : 0 ≤ (∑ j ∈ range 4, |(multiplier j : ℝ)|) := sum_nonneg fun _ _ => abs_nonneg _
      apply mul_le_mul (mul_le_mul_of_nonneg_left hrdiv hs)
        (pow_le_pow_left₀ (mul_nonneg hr0 hw) (mul_le_mul_of_nonneg_right hr1 hw) n)
        (pow_nonneg (mul_nonneg hr0 hw) n)
      exact mul_nonneg hs (div_nonneg (hr0.trans hr1) (sub_nonneg.mpr h1.le))

def adjustedWeight (r : ℝ) (n : ℕ) : ℝ :=
  |coeff n (adjusted r)| * (weight : ℝ)^n

theorem adjusted_summable_bound {r : ℝ} (hl : (left : ℝ) ≤ r) (hh : r ≤ (right : ℝ))
    (hr : evaluated r = 0) :
    Summable (fun i => adjustedWeight r (i+1)) ∧
      (∑' i, adjustedWeight r (i+1)) < 1/2 := by
  have h0 : (0 : ℝ) ≤ r := le_trans (by exact_mod_cast endpoints.1.le) hl
  have hw : (0 : ℝ) ≤ (weight : ℝ) := by norm_num [weight]
  let R := (right : ℝ)*(weight : ℝ)
  have hR0 : 0 ≤ R := by norm_num [R, right, weight]
  have hR1 : R < 1 := by norm_num [R, right, weight]
  let M := (∑ j ∈ range 4, |(multiplier j : ℝ)|) * ((right : ℝ) / (1-(right : ℝ)))
  have hgeom : Summable (fun i : ℕ => (M * R^16) * R^i) :=
    (summable_geometric_of_lt_one hR0 hR1).mul_left _
  have ht (i : ℕ) : adjustedWeight r (i+1+15) ≤ (M * R^16) * R^i := by
    have hb := weighted_tail_point h0 hh hr (i+1+15) (by omega)
    calc
      _ ≤ M * R^(i+1+15) := hb
      _ = _ := by rw [show i+1+15=16+i by omega, pow_add, ← mul_assoc]
  have htail : Summable (fun i => adjustedWeight r (i+1+15)) :=
    hgeom.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (pow_nonneg hw _)) ht
  have ha : Summable (fun i => adjustedWeight r (i+1)) := by
    apply (summable_nat_add_iff 15).mp
    exact htail
  have he : (∑' i : ℕ, adjustedWeight r (i+1+15)) < (1/9 : ℝ) := by
    apply (Summable.tsum_le_tsum ht htail hgeom).trans_lt
    rw [tsum_mul_left, tsum_geometric_of_lt_one hR0 hR1]
    have hcast := (Rat.cast_lt (K := ℝ)).mpr tailNorm
    push_cast at hcast
    simpa only [M, R, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm] using hcast
  have hf : (∑ i ∈ range 15, adjustedWeight r (i+1)) < (1/3 : ℝ) := by
    have hc := (Rat.cast_lt (K := ℝ)).mpr finiteNorm
    rw [show Icc 1 15 = Ico 1 16 by decide, sum_Ico_eq_sum_range] at hc
    push_cast at hc
    apply lt_of_le_of_lt _ hc
    apply sum_le_sum
    intro i hi
    rw [Nat.add_comm 1 i]
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Rat.cast_max, Rat.cast_abs] using adjusted_coeff_interval hl hh (i+1))
      (pow_nonneg hw _)
  refine ⟨ha, ?_⟩
  have hs := ha.sum_add_tsum_nat_add 15
  linarith

end
end InverseThueMorse
