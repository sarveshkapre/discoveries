import TableDistribution

/-! Rational enclosures for the eleven natural logarithms needed by the
table certificate. Each endpoint has denominator 10^6. -/
namespace CsirmazAudit.Counterexample175
open Real

private noncomputable abbrev series (x : ℝ) : ℝ := ∑ i ∈ Finset.range 9, x ^ (2 * i + 1) / (2 * i + 1)

private theorem bounds (x : ℝ) (nonneg : 0 ≤ x) (small : x < 1) :
    2 * series x ≤ log ((1 + x)/(1 - x)) ∧
      log ((1 + x)/(1 - x)) ≤ 2 * (series x + x^19 / (1-x^2)) := by
  constructor
  · linarith [Real.sum_range_le_log_div nonneg small 9]
  · linarith [Real.log_div_le_sum_range_add nonneg small 9]

private theorem bounds_two : 6931471 / 10000000 ≤ log 2 ∧ log 2 ≤ 6931472 / 10000000 := by
  have h := bounds (1/3) (by norm_num) (by norm_num)
  norm_num [series, Finset.sum_range_succ] at h
  constructor <;> linarith [h.1,h.2]

private theorem bounds_prime (p m : ℕ) (k : ℕ) (x : ℝ) (hm : m = 2^k)
    (hp : p ≠ 0) (hzero : 0 ≤ x) (hsmall : x < 1)
    (eq : (1 + x)/(1 - x) = (p : ℝ) / m) :
    (k : ℝ) * (6931471/10000000) + 2 * series x ≤ log (p : ℝ) ∧
      log (p : ℝ) ≤ (k : ℝ) * (6931472/10000000) +
        2 * (series x + x^19/(1-x^2)) := by
  have h := bounds x hzero hsmall
  have hm' : (m : ℝ) ≠ 0 := by rw [hm, Nat.cast_pow, Nat.cast_ofNat]; positivity
  rw [eq, log_div (Nat.cast_ne_zero.mpr hp) hm', hm, Nat.cast_pow, Nat.cast_ofNat, log_pow] at h
  have hk : 0 ≤ (k : ℝ) := by positivity
  have lo := mul_le_mul_of_nonneg_left bounds_two.1 hk
  have hi := mul_le_mul_of_nonneg_left bounds_two.2 hk
  exact ⟨by linarith [h.1,lo], by linarith [h.2,hi]⟩

def logLower : ℕ → ℤ
  | 2 => 693146
  | 3 => 1098611
  | 5 => 1609436
  | 7 => 1945909
  | 11 => 2397894
  | 13 => 2564948
  | 17 => 2833212
  | 37 => 3610916
  | 53 => 3970290
  | 241 => 5484795
  | 409 => 6013714
  | _ => 0

def logUpper (p : ℕ) : ℤ := logLower p + 3

set_option maxHeartbeats 3000000 in
theorem table_log_bounds (p : ℕ) (hp : p ∈ logPrimes) :
    (logLower p : ℝ) / 1000000 ≤ log (p : ℝ) ∧
      log (p : ℝ) ≤ (logUpper p : ℝ) / 1000000 := by
  simp only [logPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num [logLower, logUpper]
    exact ⟨by linarith [bounds_two.1], by linarith [bounds_two.2]⟩
  · have h := bounds_prime 3 2 1 (1/5) (by decide)
      (by decide) (by norm_num) (by norm_num) (by norm_num)
    norm_num [series, Finset.sum_range_succ] at h
    norm_num [logLower, logUpper]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · have h := bounds_prime 5 4 2 (1/9) (by decide)
      (by decide) (by norm_num) (by norm_num) (by norm_num)
    norm_num [series, Finset.sum_range_succ] at h
    norm_num [logLower, logUpper]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · have h := bounds_prime 7 4 2 (3/11) (by decide)
      (by decide) (by norm_num) (by norm_num) (by norm_num)
    norm_num [series, Finset.sum_range_succ] at h
    norm_num [logLower, logUpper]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · have h := bounds_prime 11 8 3 (3/19) (by decide)
      (by decide) (by norm_num) (by norm_num) (by norm_num)
    norm_num [series, Finset.sum_range_succ] at h
    norm_num [logLower, logUpper]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · have h := bounds_prime 13 8 3 (5/21) (by decide)
      (by decide) (by norm_num) (by norm_num) (by norm_num)
    norm_num [series, Finset.sum_range_succ] at h
    norm_num [logLower, logUpper]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · have h := bounds_prime 17 16 4 (1/33) (by decide)
      (by decide) (by norm_num) (by norm_num) (by norm_num)
    norm_num [series, Finset.sum_range_succ] at h
    norm_num [logLower, logUpper]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · have h := bounds_prime 37 32 5 (5/69) (by decide)
      (by decide) (by norm_num) (by norm_num) (by norm_num)
    norm_num [series, Finset.sum_range_succ] at h
    norm_num [logLower, logUpper]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · have h := bounds_prime 53 32 5 (21/85) (by decide)
      (by decide) (by norm_num) (by norm_num) (by norm_num)
    norm_num [series, Finset.sum_range_succ] at h
    norm_num [logLower, logUpper]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · have h := bounds_prime 241 128 7 (113/369) (by decide)
      (by decide) (by norm_num) (by norm_num) (by norm_num)
    norm_num [series, Finset.sum_range_succ] at h
    norm_num [logLower, logUpper]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  · have h := bounds_prime 409 256 8 (153/665) (by decide)
      (by decide) (by norm_num) (by norm_num) (by norm_num)
    norm_num [series, Finset.sum_range_succ] at h
    norm_num [logLower, logUpper]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

#print axioms table_log_bounds
end CsirmazAudit.Counterexample175
