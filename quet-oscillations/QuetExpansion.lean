module

public import QuetPowers

@[expose] public section

/-!
# All orders above the linear scale

Index 0 is the first correction. A truncation of length r has indices 0,...,r−1.
The constants in the transport error are independent of r. No passage to an
infinite sum is used in the finite-order result.
-/

namespace Quet
open Finset Real Filter Asymptotics Topology

noncomputable section

def exponent (k : ℕ) : ℝ := 1 + (1 / 2 : ℝ) ^ (k + 1)

@[simp] lemma exponent_zero : exponent 0 = 3 / 2 := by norm_num [exponent]

lemma exponent_succ (k : ℕ) : exponent (k+1) = lowerOrder (exponent k) := by
  unfold exponent lowerOrder
  rw [pow_succ _ (k+1)]
  ring

lemma exponent_gt (k : ℕ) : 1 < exponent k := by
  unfold exponent
  exact lt_add_of_pos_right _ (by positivity)

lemma exponent_drop (k : ℕ) : exponent (k + 1) < exponent k := by
  rw [exponent_succ, lowerOrder]
  linarith [exponent_gt k]

lemma exponent_le (k : ℕ) : exponent k ≤ 3 / 2 := by
  induction k with
  | zero => exact exponent_zero.le
  | succ k ih => exact (exponent_drop k).le.trans ih

/-- Coefficients for n²/2 − a(n), starting with √2/3. -/
def coeff : ℕ → ℝ
  | 0 => √2 / 3
  | k+1 => coeff k * response (exponent k) * (2 : ℝ) ^ exponent (k+1)

def term (k n : ℕ) : ℝ := coeff k * (n : ℝ) ^ exponent k

def approx (r n : ℕ) : ℝ := ∑ k ∈ range r, term k n

@[simp] lemma approx_zero (n : ℕ) : approx 0 n = 0 := by simp [approx]

lemma approx_succ (r n : ℕ) : approx (r+1) n = approx r n + term r n :=
  sum_range_succ _ _

lemma term_zero (n : ℕ) : term 0 n = root n ^ 3 / 6 := by
  rw [term, exponent_zero, three_halves_eq _ (by positivity), coeff,
    pow_succ (root n) 2, root_sq, root, Real.sqrt_mul (by norm_num)]
  ring

lemma coeff_sign (k : ℕ) : 0 < (-1 : ℝ) ^ k * coeff k := by
  induction k with
  | zero => rw [pow_zero, one_mul, coeff]; positivity
  | succ k ih =>
    have h := (response_range (exponent_gt k) (exponent_le k)).2
    rw [coeff, pow_succ]
    calc
      0 < ((-1 : ℝ)^k * coeff k) * (-response (exponent k)) * (2 : ℝ)^exponent (k+1) :=
        mul_pos (mul_pos ih (neg_pos.mpr h)) (by positivity)
      _ = _ := by ring

lemma coeff_ne_zero (k : ℕ) : coeff k ≠ 0 := by
  intro h
  simpa [h] using coeff_sign k

lemma coeff_decay (k : ℕ) : |coeff (k+1)| ≤ |coeff k| / 2 := by
  obtain ⟨hl, hu⟩ := response_range (exponent_gt k) (exponent_le k)
  have hr : |response (exponent k)| ≤ 1 / 10 := by rw [abs_of_neg hu]; linarith
  have hp : (2 : ℝ) ^ exponent (k+1) ≤ 4 :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show exponent (k+1) ≤ (2 : ℝ) by linarith [exponent_le (k+1)])).trans (by norm_num)
  rw [coeff, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < (2 : ℝ) ^ exponent (k+1))]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hr (abs_nonneg _)) hp (by positivity)
    (by positivity)).trans ?_
  linarith [abs_nonneg (coeff k)]

lemma coeff_mass (r : ℕ) : ∑ k ∈ range r, |coeff k| + 2 * |coeff r| ≤ 1 := by
  induction r with
  | zero =>
    rw [sum_range_zero, coeff, abs_of_pos (by positivity : 0 < √(2 : ℝ) / 3)]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  | succ r ih =>
    rw [sum_range_succ]
    linarith [coeff_decay r]

lemma coeff_mass_le (r : ℕ) : ∑ k ∈ range r, |coeff k| ≤ 1 := by
  linarith [coeff_mass r, abs_nonneg (coeff r)]

/-- Transport a single term with its actual coefficient. -/
lemma Block.term_error {n p j : ℕ} (h : Block n p j) (k : ℕ) :
    |transfer (term k) p - term (k+1) n| ≤ |coeff k| * (100 * (n : ℝ)) := by
  unfold term
  rw [transfer_smul (coeff k) (fun i => (i : ℝ) ^ exponent k), show coeff (k+1) = _ from coeff.eq_2 k, exponent_succ,
    mul_assoc (coeff k), mul_assoc (coeff k), ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h.power_error (exponent_gt k) (exponent_le k)) (abs_nonneg _)

/-- Residual after exactly r corrections. -/
def residual (r n : ℕ) : ℝ := gap n - approx r n

lemma residual_succ (r n : ℕ) : residual (r+1) n = residual r n - term r n := by
  rw [residual, approx_succ, residual, sub_add_eq_sub_sub]

@[simp] lemma residual_zero (n : ℕ) : residual 0 n = gap n := by simp [residual]

/-- Transport a whole truncation. The sum of the local errors stays bounded. -/
theorem Block.truncation_error {n p j : ℕ} (h : Block n p j) (r : ℕ) :
    |residual (r+1) n - transfer (residual r) p| ≤ 292 * (n : ℝ) := by
  suffices |residual (r+1) n - transfer (residual r) p| ≤
      (192 + 100 * ∑ k ∈ range r, |coeff k|) * (n : ℝ) by
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith [coeff_mass_le r]) (by positivity))
  induction r with
  | zero =>
    simp only [residual_succ, residual_zero, term_zero, show residual 0 = gap from
      funext residual_zero, sum_range_zero, mul_zero, add_zero]
    exact h.transfer_bound
  | succ r ih =>
    have htr : transfer (residual (r+1)) p =
        transfer (residual r) p - transfer (term r) p := by
      rw [show residual (r+1) = fun i => residual r i - term r i from funext (residual_succ r),
        transfer_sub]
    rw [residual_succ (r+1), htr, sum_range_succ]
    rw [show residual (r+1) n - term (r+1) n - (transfer (residual r) p - transfer (term r) p)
        = residual (r+1) n - transfer (residual r) p +
          (transfer (term r) p - term (r+1) n) by ring]
    exact (abs_add_le _ _).trans ((add_le_add ih (h.term_error r)).trans_eq (by ring))

/-- A bound on a function up to p gives a bound on its transfer at p. -/
lemma transfer_sup_bound {f : ℕ → ℝ} {p : ℕ} (hp : 1 ≤ p) {B : ℝ}
    (hb : ∀ i, 1 ≤ i → i ≤ p → |f i| ≤ B) :
    |transfer f p| ≤ 3 / 2 * (p : ℝ) * B := by
  have hs : |partialSum f p| ≤ (p : ℝ) * B := by
    apply (abs_sum_le_sum_abs _ (range p)).trans
    have g := sum_le_card_nsmul (range p) (fun i => |f (i + 1)|) B
      (fun i hi => hb _ (Nat.succ_pos _) (mem_range.mp hi))
    simpa only [card_range, nsmul_eq_mul] using g
  unfold transfer
  apply (abs_sub _ _).trans
  rw [abs_div, abs_mul, Nat.abs_cast, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [mul_le_mul_of_nonneg_left (hb p hp le_rfl) (Nat.cast_nonneg (α := ℝ) p)]

lemma Block.power_step {n p j : ℕ} (h : Block n p j) (k : ℕ) :
    (p : ℝ) * (p : ℝ) ^ exponent k ≤ 64 * (n : ℝ) ^ exponent (k+1) := by
  have hp : 0 < (p : ℝ) := by linarith [h.one_le]
  have he : 0 ≤ exponent (k+1) := by linarith [exponent_gt (k+1)]
  calc
    _ = ((p : ℝ)^2) ^ exponent (k+1) := by
      rw [← Real.rpow_natCast_mul hp.le, exponent_succ, lowerOrder]
      push_cast
      rw [show (2 : ℝ) * ((exponent k + 1) / 2) = exponent k + 1 by ring,
        Real.rpow_add_one hp.ne', mul_comm]
    _ ≤ (8 * (n : ℝ)) ^ exponent (k+1) := Real.rpow_le_rpow (sq_nonneg _) h.index_sq he
    _ ≤ _ := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 8)
        (by linarith [exponent_le (k+1)] : exponent (k+1) ≤ (2 : ℝ))).trans (by norm_num)

/-- Explicit witnesses, chosen for simplicity rather than size. -/
def errorConstant : ℕ → ℝ
  | 0 => 4
  | k+1 => 292 + 96 * errorConstant k

lemma errorConstant_pos (k : ℕ) : 0 < errorConstant k := by
  induction k with
  | zero => rw [errorConstant]; norm_num
  | succ k ih => rw [errorConstant]; positivity

/-- A finite expansion, valid from n = 1 for every truncation length. -/
theorem pointwise_expansion (r : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    |residual r n| ≤ errorConstant r * (n : ℝ) ^ exponent r := by
  induction r generalizing n with
  | zero =>
    rw [residual_zero, exponent_zero, errorConstant, three_halves_eq _ (by positivity), abs_le]
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : 1 ≤ (n : ℝ) * √n := one_le_mul_of_one_le_of_one_le hn' (Real.one_le_sqrt.mpr hn')
    obtain ⟨hl, hu⟩ := deficit_bound hn
    constructor <;> linarith [twice_gap n]
  | succ r ih =>
    obtain ⟨p,j,h⟩ := block_cover hn
    have hc := (errorConstant_pos r).le
    have hb : ∀ i, 1 ≤ i → i ≤ p → |residual r i| ≤ errorConstant r * (p : ℝ) ^ exponent r :=
      fun i hi hip => (ih hi).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
        (by positivity) (by exact_mod_cast hip) (by linarith [exponent_gt r])) hc)
    have hs := transfer_sup_bound h.positive hb
    have ha := mul_le_mul_of_nonneg_left (h.power_step r) hc
    have hl : (n : ℝ) ≤ (n : ℝ) ^ exponent (r+1) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ n by exact_mod_cast hn) (exponent_gt (r+1)).le
    rw [errorConstant]
    calc
      _ ≤ |residual (r+1) n - transfer (residual r) p| + |transfer (residual r) p| :=
        by simpa only [sub_add_cancel] using
          abs_add_le (residual (r+1) n - transfer (residual r) p) (transfer (residual r) p)
      _ ≤ _ := by linarith only [h.truncation_error r, hl, hs, ha]

theorem finite_expansion (r : ℕ) :
    (fun n => gap n - approx r n) =O[atTop] (fun n : ℕ => (n : ℝ)^exponent r) := by
  apply IsBigO.of_bound (errorConstant r)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity :
    0 ≤ (n : ℝ)^exponent r)]
  exact pointwise_expansion r hn

/-- A smaller power divided by a larger one tends to zero. -/
lemma power_quotient {s t : ℝ} (hst : s < t) :
    Tendsto (fun n : ℕ => (n : ℝ)^s / (n : ℝ)^t) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hst)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  simp only [Function.comp_apply, neg_sub, Real.rpow_sub hn']

/-- Every next term is sharp, including its sign. -/
theorem next_term (r : ℕ) :
    Tendsto (fun n : ℕ => (gap n - approx r n) / (n : ℝ) ^ exponent r)
      atTop (𝓝 (coeff r)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (power_quotient (exponent_drop r)).const_mul (errorConstant (r+1))
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall (fun n => norm_nonneg _)) ?_ h
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hx : 0 < (n : ℝ) ^ exponent r := by positivity
  rw [Real.norm_eq_abs, div_sub' hx.ne', abs_div, abs_of_pos hx,
    ← mul_div_assoc, div_le_div_iff_of_pos_right hx]
  have g := pointwise_expansion (r+1) hn
  rw [residual_succ, residual, term, mul_comm (coeff r)] at g
  exact g

end
end Quet
