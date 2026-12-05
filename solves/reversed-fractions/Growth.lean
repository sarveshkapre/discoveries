import Greedy

open Filter
open scoped Topology

namespace ReversedFractions

noncomputable def rate : ℝ := 1 + Real.sqrt 2

private noncomputable def logDenom (n : ℕ) : ℝ := Real.log (denom n)

private theorem log_step (n : ℕ) :
    ∃ e : ℝ, 0 ≤ e ∧ e ≤ 1 ∧ logDenom (n + 2) = 2 * logDenom (n + 1) + logDenom n + e := by
  let x : ℝ := denom (n + 1)
  have hx : 1 ≤ x := by
    dsimp [x]
    exact_mod_cast denom_pos (n + 1)
  have h0 : 0 < (denom n : ℝ) := by exact_mod_cast denom_pos n
  have hx' : 0 < x := by linarith
  have hxx : 1 ≤ x ^ 2 := by nlinarith
  have hx2 : 0 < x ^ 2 := by positivity
  let r := 1 + (x ^ 2)⁻¹
  have hr : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  have hr' : r ≤ 2 := by
    have := inv_le_one_of_one_le₀ hxx
    dsimp [r]
    linarith
  have hfactor : x ^ 2 * r = x ^ 2 + 1 := by
    dsimp [r]
    field_simp
  refine ⟨Real.log r, Real.log_nonneg hr, ?_, ?_⟩
  · have := Real.log_le_sub_one_of_pos (lt_of_lt_of_le zero_lt_one hr)
    linarith
  · unfold logDenom
    rw [denom.eq_3 n]
    push_cast
    change Real.log ((x ^ 2 + 1) * denom n) = _
    rw [← hfactor, Real.log_mul (by positivity) h0.ne',
      Real.log_mul hx2.ne' (lt_of_lt_of_le zero_lt_one hr).ne', Real.log_pow]
    change 2 * Real.log x + Real.log r + Real.log (denom n) = _
    ring

private theorem rate_sq : rate ^ 2 = 2 * rate + 1 := by
  unfold rate
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem rate_error : |2 - rate| ≤ 1 / 2 := by
  have hs := Real.sqrt_nonneg (2 : ℝ)
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  unfold rate
  apply abs_le.mpr
  constructor <;> nlinarith

private theorem denom_error (n : ℕ) : |logDenom (n + 1) - rate * logDenom n| ≤ 2 := by
  induction n with
  | zero =>
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    rw [logDenom, logDenom]
    norm_num [denom, abs_of_nonneg (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
    linarith
  | succ n ih =>
    obtain ⟨e, he0, he1, he⟩ := log_step n
    have hprod : |(2 - rate) * (logDenom (n + 1) - rate * logDenom n)| ≤ 1 := by
      rw [abs_mul]
      calc
        _ ≤ (1 / 2) * 2 := mul_le_mul rate_error ih (abs_nonneg _) (by norm_num)
        _ = 1 := by norm_num
    have hEq : logDenom (n + 2) - rate * logDenom (n + 1) =
        (2 - rate) * (logDenom (n + 1) - rate * logDenom n) + e := by
      rw [he]
      nlinarith [congrArg (fun z : ℝ => z * logDenom n) rate_sq]
    rw [hEq]
    exact (abs_add_le ..).trans (by rw [abs_of_nonneg he0]; linarith)

private theorem log_digit (n : ℕ) :
    Real.log (digit (n + 1)) = logDenom (n + 1) + logDenom n := by
  have hn : (denom n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (denom_pos n).ne'
  have hnp : (denom (n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (denom_pos (n + 1)).ne'
  unfold logDenom
  rw [digit, Nat.cast_mul, Real.log_mul hnp hn]

private theorem log_digit_to_infinity : Tendsto (fun n => Real.log (digit (n + 1))) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) (Real.tendsto_log_atTop.comp denom_to_infinity)
  rw [log_digit]
  have h : 1 ≤ (denom (n + 1) : ℝ) := by exact_mod_cast denom_pos (n + 1)
  change logDenom n ≤ logDenom (n + 1) + logDenom n
  exact le_add_of_nonneg_left (Real.log_nonneg h)

theorem logarithm_ratio :
    Tendsto (fun n => Real.log (digit (n + 1)) / Real.log (digit n)) atTop (𝓝 rate) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  let error := fun n => Real.log (digit (n + 2)) - rate * Real.log (digit (n + 1))
  have hb (n : ℕ) : |error n| ≤ 4 := by
    dsimp [error]
    rw [log_digit (n + 1), log_digit n]
    have h : logDenom (n + 2) + logDenom (n + 1) - rate * (logDenom (n + 1) + logDenom n) =
        (logDenom (n + 2) - rate * logDenom (n + 1)) +
        (logDenom (n + 1) - rate * logDenom n) := by ring
    rw [h]
    exact (abs_add_le ..).trans (by linarith [denom_error (n + 1), denom_error n])
  have hquot := tendsto_bdd_div_atTop_nhds_zero
    (Eventually.of_forall fun n => (abs_le.mp (hb n)).1)
    (Eventually.of_forall fun n => (abs_le.mp (hb n)).2) log_digit_to_infinity
  have hmain : Tendsto (fun n => error n / Real.log (digit (n + 1)) + rate) atTop (𝓝 rate) := by
    simpa only [zero_add] using hquot.add tendsto_const_nhds
  refine hmain.congr' ?_
  filter_upwards [log_digit_to_infinity.eventually_gt_atTop 0] with n hn
  dsimp only [error]
  field_simp [hn.ne']
  ring

/-- Existence, literal lexicographic minimality, and the conjectured growth rate. -/
theorem havermann_hanna : ∃ a : ℕ → ℕ, Valid a ∧
    (∀ b : ℕ → ℕ, Valid b → ∀ n, (∀ i < n, b i = a i) → a n ≤ b n) ∧
    Tendsto (fun n => Real.log (a (n + 1)) / Real.log (a n)) atTop (𝓝 (1 + Real.sqrt 2)) :=
  ⟨digit, digit_valid, fun _ hb n h => digit_lex_min hb n h, logarithm_ratio⟩

/-- The conclusion for every stream satisfying the source's minimality condition. -/
theorem havermann_hanna_for_all {a : ℕ → ℕ} (ha : Valid a)
    (hmin : ∀ b : ℕ → ℕ, Valid b → ∀ n, (∀ i < n, b i = a i) → a n ≤ b n) :
    (∀ n, a n ∣ a (n + 1)) ∧
    Tendsto (fun n => Real.log (a (n + 1)) / Real.log (a n)) atTop (𝓝 (1 + Real.sqrt 2)) := by
  rw [digit_unique ha hmin]
  exact ⟨digit_dvd_next, logarithm_ratio⟩

/-- The OEIS index-eight entry has 83 decimal digits, and index nine has 199. -/
theorem eighth_and_ninth_lengths :
    10 ^ 82 ≤ digit 7 ∧ digit 7 < 10 ^ 83 ∧
    10 ^ 198 ≤ digit 8 ∧ digit 8 < 10 ^ 199 := by
  decide +kernel

end ReversedFractions

#print axioms ReversedFractions.havermann_hanna
#print axioms ReversedFractions.havermann_hanna_for_all
#print axioms ReversedFractions.eighth_and_ninth_lengths
