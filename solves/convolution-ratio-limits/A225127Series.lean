import A225127Root

namespace InverseNonprimes

open Finset PowerSeries

noncomputable section

def geom : ℝ⟦X⟧ := mk 1
def input (r : ℝ) : ℝ⟦X⟧ := mk (term r)
def p (r : ℝ) : ℝ⟦X⟧ := 1 + C ((3/2)*r) * X
def q (r : ℝ) : ℝ⟦X⟧ := input r * geom
def adjusted (r : ℝ) : ℝ⟦X⟧ := p r * q r

theorem coeff_geom_mul (w : ℝ⟦X⟧) (n : ℕ) :
    coeff n (w*geom) = ∑ i ∈ range (n+1), coeff i w := by
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp [geom]

theorem q_coeff (r : ℝ) (n : ℕ) :
    coeff n (q r) = ∑ i ∈ range (n+1), term r i := by
  rw [q, coeff_geom_mul]
  simp [input]

theorem q_coeff_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 2/3)
    (hz : evaluated r = 0) (n : ℕ) :
    |coeff n (q r)| ≤ 4 * ((3/2)*r)^(n+1) / (1-(3/2)*r) := by
  have hs := (term_summable hr0 hr1).sum_add_tsum_nat_add (n+1)
  change _ = evaluated r at hs
  rw [hz, ← q_coeff] at hs
  have heq := eq_neg_of_add_eq_zero_left hs
  rw [heq, abs_neg]
  exact tail_bound hr0 hr1 _

theorem p_mul_coeff_succ (r : ℝ) (w : ℝ⟦X⟧) (n : ℕ) :
    coeff (n+1) (p r*w) = coeff (n+1) w + ((3/2)*r) * coeff n w := by
  rw [p, add_mul, one_mul, mul_assoc, map_add, coeff_C_mul, coeff_succ_X_mul]

theorem p_mul_coeff_zero (r : ℝ) (w : ℝ⟦X⟧) :
    coeff 0 (p r*w) = coeff 0 w := by
  simp [p, coeff_zero_eq_constantCoeff]

theorem adjusted_zero (r : ℝ) : coeff 0 (adjusted r) = 1 := by
  rw [adjusted, p_mul_coeff_zero, q_coeff, sum_range_one, term_eq_scaled, d_zero]
  norm_num

private theorem coeff_product_finite (r : ℝ) (n : ℕ) (hn : n < 96) :
    coeff n (p r*input r) = (productEntry n : ℝ)*r^n := by
  cases n with
  | zero =>
    rw [p_mul_coeff_zero, input, coeff_mk, term, signed_eq_finite hn]
    simp [productEntry]
  | succ n =>
    rw [p_mul_coeff_succ]
    simp only [input, coeff_mk, term, productEntry, Rat.cast_add, Rat.cast_mul,
      Rat.cast_div, Rat.cast_ofNat, Rat.cast_intCast]
    rw [signed_eq_finite hn, signed_eq_finite (show n < 96 by omega), pow_succ]
    ring

private theorem adjusted_coeff_finite (r : ℝ) (n : ℕ) (hn : n < 96) :
    coeff n (adjusted r) = ∑ i ∈ range (n+1), (productEntry i : ℝ) * r^i := by
  rw [adjusted, q, ← mul_assoc, coeff_geom_mul]
  exact sum_congr rfl fun i hi => coeff_product_finite r i (by have := mem_range.mp hi; omega)

private theorem between_endpoints {a x lo hi : ℝ} (hl : lo ≤ x) (hh : x ≤ hi) :
    min (a*lo) (a*hi) ≤ a*x ∧ a*x ≤ max (a*lo) (a*hi) := by
  by_cases ha : 0 ≤ a
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left hl ha),
      (mul_le_mul_of_nonneg_left hh ha).trans (le_max_right _ _)⟩
  · have ha' := le_of_not_ge ha
    exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left hh ha'),
      (mul_le_mul_of_nonpos_left hl ha').trans (le_max_left _ _)⟩

theorem adjusted_coeff_interval {r : ℝ} (hl : (left : ℝ) ≤ r) (hh : r ≤ (right : ℝ))
    (n : ℕ) (hn : n < 96) :
    |coeff n (adjusted r)| ≤ (max |lower n| |upper n| : ℚ) := by
  have h0 : (0 : ℝ) ≤ (left : ℝ) := by exact_mod_cast endpoints.1.le
  have hb (i : ℕ) := between_endpoints (a := (productEntry i : ℝ))
    (pow_le_pow_left₀ h0 hl i) (pow_le_pow_left₀ (h0.trans hl) hh i)
  have hlow : (lower n : ℝ) ≤ coeff n (adjusted r) := by
    rw [adjusted_coeff_finite r n hn]
    simp only [lower, Rat.cast_sum, Rat.cast_min, Rat.cast_mul, Rat.cast_pow]
    exact sum_le_sum fun i _ => (hb i).1
  have hupp : coeff n (adjusted r) ≤ (upper n : ℝ) := by
    rw [adjusted_coeff_finite r n hn]
    simp only [upper, Rat.cast_sum, Rat.cast_max, Rat.cast_mul, Rat.cast_pow]
    exact sum_le_sum fun i _ => (hb i).2
  push_cast
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (lower n : ℝ), le_max_left |(lower n : ℝ)| |(upper n : ℝ)|]
  · exact hupp.trans ((le_abs_self _).trans (le_max_right _ _))

def adjustedWeight (r : ℝ) (n : ℕ) : ℝ :=
  |coeff n (adjusted r)| * (weight : ℝ)^n

theorem weighted_tail_point {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ (right : ℝ))
    (hz : evaluated r = 0) (n : ℕ) :
    adjustedWeight r (n+1) ≤
      (12*(right : ℝ)/(1-(3/2)*(right : ℝ))) * ((3/2)*(right : ℝ)*(weight : ℝ))^(n+1) := by
  have hu : (right : ℝ) < 2/3 := by norm_num [right]
  have hw : (0 : ℝ) ≤ (weight : ℝ) := by norm_num [weight]
  let b : ℝ := (3/2)*r
  let u : ℝ := (right : ℝ)
  let B : ℝ := (3/2)*u
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hbB : b ≤ B := by dsimp [b, B, u]; linarith
  have hB : B < 1 := by dsimp [B,u]; linarith
  have hb1 : b < 1 := hbB.trans_lt hB
  have ha : |coeff (n+1) (adjusted r)| ≤ (12*r/(1-b))*b^(n+1) := by
    rw [adjusted, p_mul_coeff_succ]
    calc
      _ ≤ |coeff (n+1) (q r)| + ((3/2)*r)*|coeff n (q r)| := by
        simpa only [abs_mul, abs_of_nonneg hb, b] using
          abs_add_le (coeff (n+1) (q r)) (((3/2)*r)*coeff n (q r))
      _ ≤ 4*b^(n+1+1)/(1-b) + ((3/2)*r)*(4*b^(n+1)/(1-b)) := by
        apply add_le_add (q_coeff_bound hr0 (hr1.trans_lt hu) hz (n+1))
        exact mul_le_mul_of_nonneg_left (q_coeff_bound hr0 (hr1.trans_lt hu) hz n) hb
      _ = _ := by rw [pow_succ b (n+1)]; unfold b; simp only [div_eq_mul_inv]; ring
  have hf : 12*r/(1-b) ≤ 12*u/(1-B) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    unfold b B
    change r ≤ u at hr1
    nlinarith
  unfold adjustedWeight
  calc
    _ ≤ (12*r/(1-b))*b^(n+1)*(weight : ℝ)^(n+1) :=
      mul_le_mul_of_nonneg_right ha (pow_nonneg hw _)
    _ = (12*r/(1-b)) * (b*(weight : ℝ))^(n+1) := by rw [mul_pow]; ring
    _ ≤ (12*u/(1-B)) * (B*(weight : ℝ))^(n+1) := by
      apply mul_le_mul hf (pow_le_pow_left₀ (mul_nonneg hb hw) (mul_le_mul_of_nonneg_right hbB hw) _)
        (by positivity)
      exact div_nonneg (by dsimp [u]; linarith) (by linarith)

theorem adjusted_summable_bound {r : ℝ} (hl : (left : ℝ) ≤ r) (hh : r ≤ (right : ℝ))
    (hz : evaluated r = 0) :
    Summable (fun i => adjustedWeight r (i+1)) ∧
      (∑' i, adjustedWeight r (i+1)) < 1/2 := by
  have h0 : 0 ≤ r := le_trans (by exact_mod_cast endpoints.1.le) hl
  have hw : (0 : ℝ) ≤ (weight : ℝ) := by norm_num [weight]
  let R := (3/2)*(right : ℝ)*(weight : ℝ)
  have hR0 : 0 ≤ R := by norm_num [R, right, weight]
  have hR1 : R < 1 := by norm_num [R, right, weight]
  let M := 12*(right : ℝ)/(1-(3/2)*(right : ℝ))
  have hgeom : Summable (fun i : ℕ => (M*R^16)*R^i) :=
    (summable_geometric_of_lt_one hR0 hR1).mul_left _
  have ht (i : ℕ) : adjustedWeight r (i+1+15) ≤ (M*R^16)*R^i := by
    rw [show i+1+15=i+15+1 by omega]
    calc
      _ ≤ M*R^(i+15+1) := weighted_tail_point h0 hh hz (i+15)
      _ = _ := by rw [show i+15+1=16+i by omega, pow_add, ← mul_assoc]
  have htail : Summable (fun i => adjustedWeight r (i+1+15)) :=
    hgeom.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (pow_nonneg hw _)) ht
  have ha : Summable (fun i => adjustedWeight r (i+1)) := by
    apply (summable_nat_add_iff 15).mp
    exact htail
  have he : (∑' i : ℕ, adjustedWeight r (i+1+15)) < (1/8 : ℝ) := by
    apply (Summable.tsum_le_tsum ht htail hgeom).trans_lt
    rw [tsum_mul_left, tsum_geometric_of_lt_one hR0 hR1]
    have hc := (Rat.cast_lt (K := ℝ)).mpr tailNorm
    push_cast at hc
    simpa only [M, R, div_eq_mul_inv, mul_inv_rev, mul_assoc, mul_left_comm, mul_comm] using hc
  have hf : (∑ i ∈ range 15, adjustedWeight r (i+1)) < (1/4 : ℝ) := by
    have hc := (Rat.cast_lt (K := ℝ)).mpr finiteNorm
    push_cast at hc
    apply lt_of_le_of_lt _ hc
    apply sum_le_sum
    intro i hi
    have hi' : i+1 < 96 := by have := mem_range.mp hi; omega
    exact mul_le_mul_of_nonneg_right
      (by simpa only [Rat.cast_max, Rat.cast_abs] using adjusted_coeff_interval hl hh (i+1) hi')
      (pow_nonneg hw _)
  refine ⟨ha, ?_⟩
  have hs := ha.sum_add_tsum_nat_add 15
  linarith

end
end InverseNonprimes
