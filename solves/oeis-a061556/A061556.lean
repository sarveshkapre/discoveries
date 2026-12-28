import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Prime.Factorial

/-! # A strict doubling bound for factorial abundancy thresholds

The sole external input is the pair of explicit Rosser–Schoenfeld bounds
stated in `ProductEstimate`. All finite thresholds are checked in Lean.
-/

open Finset Nat ArithmeticFunction Real

namespace FactorialThreshold

noncomputable def abundancy (k : ℕ) : ℝ :=
  (sigma 1 k.factorial : ℝ) / k.factorial

def Reaches (n k : ℕ) : Prop := 0 < k ∧ n * k.factorial ≤ sigma 1 k.factorial

def Threshold (n k : ℕ) : Prop := IsLeast {u | Reaches n u} k

private lemma reaches_iff {n k : ℕ} (hk : 0 < k) :
    Reaches n k ↔ (n : ℝ) ≤ abundancy k := by
  have hp : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  rw [Reaches, and_iff_right hk, abundancy, le_div_iff₀ hp]
  norm_cast

private lemma reciprocal (k : ℕ) :
    abundancy k = ∑ d ∈ k.factorial.divisors, (1 : ℝ) / d := by
  rw [abundancy, sigma_one_apply, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
  conv_lhs =>
    rw [← Nat.sum_div_divisors k.factorial (fun d => (d : ℝ) * (k.factorial : ℝ)⁻¹)]
  apply sum_congr rfl
  intro d hd
  have hp : 0 < (k.factorial : ℝ) := by exact_mod_cast k.factorial_pos
  have hd' : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
  rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd'.ne']
  field_simp

private lemma mono : Monotone abundancy := by
  intro a b h
  rw [reciprocal, reciprocal]
  exact sum_le_sum_of_subset_of_nonneg
    (divisors_subset_of_dvd b.factorial_ne_zero (factorial_dvd_factorial h))
    (fun _ _ _ => by positivity)

def primes (k : ℕ) := (range (k + 1)).filter Nat.Prime

private lemma prime_mem {k p : ℕ} : p ∈ primes k ↔ p ≤ k ∧ p.Prime := by
  simp [primes]

private lemma primes_eq (k : ℕ) : primes k = k.factorial.primeFactors := by
  ext p
  rw [prime_mem, Nat.mem_primeFactors, and_iff_left k.factorial_ne_zero, and_comm]
  exact and_congr_right fun hp => hp.dvd_factorial.symm

private noncomputable def term (k p : ℕ) : ℝ :=
  (∑ i ∈ range (k.factorial.factorization p + 1), (p : ℝ) ^ i) /
    (p : ℝ) ^ k.factorial.factorization p

private lemma product (k : ℕ) : abundancy k = ∏ p ∈ primes k, term k p := by
  simp only [abundancy, term, primes_eq, Finset.prod_div_distrib,
    sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul k.factorial_ne_zero,
    mul_one, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow]
  congr 1
  exact_mod_cast Nat.prod_primeFactors_pow_factorization k.factorial_ne_zero

/-! ## Exact rational comparisons below 8101

A panel stores a product before cancellation. Its denominator is proved
positive independently of the numerical comparison.
-/

/-- Legendre sum over exponents from one through b. -/
private def quotients (k p : ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => quotients k p b + k / p ^ (b + 1)

/-- A single geometric series, stored as numerator and denominator. -/
private def entry (k p : ℕ) : ℕ × ℕ :=
  if 2 ≤ p ∧ Nat.gcd p (Nat.factorial (min 90 (p - 1))) = 1 then
    let t := p ^ quotients k p 12
    (p * t - 1, (p - 1) * t)
  else (1, 1)

private def panel (k : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | u + 1 =>
    let a := panel k u
    let b := entry k u
    (a.1 * b.1, a.2 * b.2)

private def hits (n k : ℕ) : Prop :=
  n * (panel k (k + 1)).2 ≤ (panel k (k + 1)).1

private instance (n k : ℕ) : Decidable (hits n k) := by unfold hits; infer_instance

private lemma test {p : ℕ} (h : p ≤ 8100) :
    (2 ≤ p ∧ Nat.gcd p (Nat.factorial (min 90 (p - 1))) = 1) ↔ Nat.Prime p := by
  constructor
  · rintro ⟨lo, eq⟩
    have e := (Nat.coprime_factorial_iff (show p ≠ 1 by omega)).mp eq
    by_contra np
    have sq := Nat.minFac_sq_le_self (by omega : 0 < p) np
    have hm := (Nat.minFac_prime (show p ≠ 1 by omega)).two_le
    have : p.minFac ≤ 90 := by nlinarith
    have : p.minFac < p := by nlinarith
    omega
  · intro hp
    exact ⟨hp.two_le, hp.coprime_factorial_of_lt (by have := hp.two_le; omega)⟩

private lemma legendre {p k : ℕ} (hp : p.Prime) (hk : k ≤ 8100) :
    quotients k p 12 = k.factorial.factorization p := by
  have h : Nat.log p k < 13 := by
    by_cases hz : k = 0
    · simp [hz]
    exact Nat.log_lt_of_lt_pow hz ((show k < 2^13 by omega).trans_le
      (Nat.pow_le_pow_left hp.two_le _))
  have aux (b : ℕ) : quotients k p b = ∑ i ∈ Ico 1 (b + 1), k / p^i := by
    induction b with
    | zero => simp [quotients]
    | succ b ih =>
      rw [quotients, ih, sum_Ico_succ_top (show 1 ≤ b + 1 by omega)]
  exact (aux 12).trans (Nat.factorization_factorial hp h).symm

private lemma entry_value {k p : ℕ} (hk : k ≤ 8100) (h : p ≤ k) :
    0 < (entry k p).2 ∧
      ((entry k p).1 : ℝ) / (entry k p).2 = if p.Prime then term k p else 1 := by
  unfold entry
  simp only [test (h.trans hk)]
  split
  next hp =>
    have hp2 := hp.two_le
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have ht : 0 < p ^ k.factorial.factorization p := by positivity
    rw [legendre hp hk]
    refine ⟨Nat.mul_pos (by omega) ht, ?_⟩
    simp only [term, Nat.cast_sub (show 1 ≤ p * p ^ k.factorial.factorization p by
      exact Nat.mul_pos hp.pos ht), Nat.cast_sub hp.one_le, Nat.cast_mul, Nat.cast_pow, Nat.cast_one]
    have hs := geom_sum_mul (p : ℝ) (k.factorial.factorization p + 1)
    rw [pow_succ, mul_comm ((p : ℝ) ^ _) (p : ℝ)] at hs
    rw [← hs, mul_comm ((p : ℝ) - 1), mul_div_mul_right _ _ (by linarith : (p : ℝ) - 1 ≠ 0)]
  next => simp

private lemma panel_value {k : ℕ} (hk : k ≤ 8100) :
    ∀ u ≤ k + 1, 0 < (panel k u).2 ∧
      ((panel k u).1 : ℝ) / (panel k u).2 =
      ∏ p ∈ range u, if p.Prime then term k p else 1 := by
  intro u hu
  induction u with
  | zero => simp [panel]
  | succ u ih =>
    obtain ⟨ha, ea⟩ := ih (by omega)
    obtain ⟨hb, eb⟩ := entry_value hk (show u ≤ k by omega)
    simp only [panel, Nat.cast_mul, prod_range_succ]
    refine ⟨Nat.mul_pos ha hb, ?_⟩
    rw [← ea, ← eb, _root_.div_mul_div_comm]

private lemma hits_iff (n : ℕ) {k : ℕ} (hk : k ≤ 8100) :
    hits n k ↔ (n : ℝ) ≤ abundancy k := by
  obtain ⟨h, e⟩ := panel_value hk (k + 1) le_rfl
  have pos : 0 < ((panel k (k + 1)).2 : ℝ) := by exact_mod_cast h
  rw [product, primes, prod_filter, ← e, le_div_iff₀ pos, hits]
  norm_cast

/-! ## The truncation error in the Euler product -/

noncomputable def mertens (k : ℕ) :=
  ∏ p ∈ primes k, (p : ℝ) / (p - 1)

private noncomputable def loss (k p : ℕ) : ℝ :=
  1 / (p : ℝ) ^ (k.factorial.factorization p + 1)

private lemma factor {p : ℕ} (hp : p.Prime) (k : ℕ) :
    term k p = (p : ℝ) / (p - 1) * (1 - loss k p) := by
  have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h0 : (0 : ℝ) < p := by linarith
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have eq := geom_sum_mul (p : ℝ) (k.factorial.factorization p + 1)
  rw [pow_succ] at eq
  unfold term loss
  rw [pow_succ]
  field_simp
  linarith

private lemma valuation {k p : ℕ} (hp : p.Prime) :
    k / p ≤ k.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (show Nat.log p k < Nat.log p k + 2 by omega)]
  have e := single_le_sum (f := fun i => k / p^i) (fun _ _ => Nat.zero_le _)
    (show 1 ∈ Ico 1 (Nat.log p k + 2) by simp)
  simpa using e

private lemma exp_bound (u : ℕ) (hu : 1 ≤ u) : (u + 1)^2 ≤ 8 * 2^(u - 1) := by
  by_cases h : u = 1
  · subst u; decide
  have hu' : 2 ≤ u := by omega
  induction u, hu' using Nat.le_induction with
  | base => decide
  | succ u h2 ih =>
    have e := ih (by omega) (by omega)
    rw [show u + 1 - 1 = (u - 1) + 1 by omega, pow_succ 2]
    nlinarith

private lemma loss_le {p k : ℕ} (hp : p ∈ primes k) :
    loss k p ≤ 8 / ((k : ℝ) + 1)^2 := by
  obtain ⟨hle, pr⟩ := prime_mem.mp hp
  let u := k / p
  have hu : 1 ≤ u := Nat.div_pos hle pr.pos
  have hq : k + 1 ≤ p * (u + 1) := Nat.lt_mul_div_succ k pr.pos
  have h : (k + 1)^2 ≤ 8 * p^(k.factorial.factorization p + 1) := by
    calc
      _ ≤ (p * (u + 1))^2 := Nat.pow_le_pow_left hq _
      _ ≤ p^2 * (8 * p^(u - 1)) := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ ((exp_bound u hu).trans
          (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left pr.two_le _)))
      _ = 8 * p^(u + 1) := by
        rw [show u + 1 = 2 + (u - 1) by omega, pow_add]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pr.pos
        (Nat.succ_le_succ (valuation pr)))
  have hp0 := pr.pos
  rw [loss, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact_mod_cast h

theorem comparison {k : ℕ} (hk : 2 ≤ k) :
    mertens k * (1 - 8 / (k + 1 : ℝ)) ≤ abundancy k ∧ abundancy k ≤ mertens k := by
  have eq : abundancy k = mertens k * ∏ p ∈ primes k, (1 - loss k p) := by
    rw [product, mertens, ← Finset.prod_mul_distrib]
    exact prod_congr rfl (fun _ h => factor (prime_mem.mp h).2 _)
  have pos : 0 ≤ mertens k := by
    apply prod_nonneg
    intro p hp
    have : (1 : ℝ) < p := by exact_mod_cast (prime_mem.mp hp).2.one_lt
    exact div_nonneg (by positivity) (by linarith)
  let r := 8 / ((k : ℝ) + 1)^2
  have rpos : 0 < r := by unfold r; positivity
  have rle : r ≤ 1 := by
    have h : (2 : ℝ) ≤ k := by exact_mod_cast hk
    exact (div_le_iff₀ (by positivity : 0 < ((k : ℝ) + 1)^2)).mpr (by nlinarith)
  have h0 (p : ℕ) (h : p ∈ primes k) : 1 - r ≤ 1 - loss k p :=
    sub_le_sub_left (loss_le h) _
  rw [eq]
  constructor
  · apply mul_le_mul_of_nonneg_left _ pos
    have card : ((primes k).card : ℝ) ≤ (k : ℝ) + 1 := by
      exact_mod_cast (show (primes k).card ≤ k + 1 by
        exact (card_filter_le (range (k + 1)) Nat.Prime).trans_eq (card_range _))
    calc
      _ = 1 + ((k : ℝ) + 1) * (-r) := by unfold r; field_simp; ring
      _ ≤ 1 + ((primes k).card : ℝ) * (-r) :=
        add_le_add_right (mul_le_mul_of_nonpos_right card (by linarith)) _
      _ ≤ (1 + -r) ^ (primes k).card := one_add_mul_le_pow (by linarith) _
      _ = ∏ _p ∈ primes k, (1 - r) := by rw [prod_const, sub_eq_add_neg]
      _ ≤ _ := prod_le_prod (fun _ _ => by linarith) h0
  · apply mul_le_of_le_one_right pos
    exact prod_le_one (fun p h => le_trans (by linarith : 0 ≤ 1 - r) (h0 p h))
      (fun p _ => sub_le_self _ (by unfold loss; positivity))

/-! ## Gain between k and 2k−1 -/

/-- Rosser and Schoenfeld (1962), Theorem 8, with C = exp γ.
Only integer arguments at least 286 and the coarse lower bound on C are needed. -/
def ProductEstimate (C : ℝ) : Prop :=
  1.77 ≤ C ∧ ∀ k : ℕ, 286 ≤ k →
    C * (Real.log k - 1 / (2 * Real.log k)) ≤ mertens k ∧
      mertens k ≤ C * (Real.log k + 1 / (2 * Real.log k))

private lemma reciprocal_log {x : ℝ} (hx : 7000 ≤ x) :
    0 < 1 / (2 * Real.log x) ∧ 1 / (2 * Real.log x) ≤ 0.058 := by
  have h := Real.log_le_log (show (0 : ℝ) < 2^25 by norm_num)
    (show 2^25 ≤ x^2 by nlinarith)
  rw [Real.log_pow, Real.log_pow] at h
  norm_num at h
  have pos : 0 < Real.log x := Real.log_pos (by linarith)
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by
    linarith [Real.log_two_gt_d9])⟩

private lemma log_step {x y : ℝ} (hx : 7000 ≤ x) (hy : y = 2 * x - 1) :
    Real.log x + 0.69 ≤ Real.log y := by
  have px : 0 < x := by linarith
  have py : 0 < y := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < 2 * x / y by positivity)
  rw [Real.log_div (by positivity) py.ne', Real.log_mul (by norm_num) px.ne'] at h
  have b : 2 * x / y ≤ 1.001 := (div_le_iff₀ py).mpr (by linarith)
  linarith [Real.log_two_gt_d9]

private lemma log_loss {y : ℝ} (hy : 13999 ≤ y) :
    Real.log y * (8 / (y + 1)) ≤ 0.007 := by
  have py : 0 < y := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < y / 2^14 by positivity)
  rw [Real.log_div py.ne' (by positivity), Real.log_pow] at h
  norm_num at h
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith [Real.log_two_lt_d9]

private lemma gain {x y : ℝ} (hx : 7000 ≤ x) (hy : y = 2 * x - 1) :
    (Real.log x + 1 / (2 * Real.log x)) + 0.567 ≤
      (Real.log y - 1 / (2 * Real.log y)) * (1 - 8 / (y + 1)) := by
  have lo : 13999 ≤ y := by linarith
  obtain ⟨hp, hb⟩ := reciprocal_log (show 7000 ≤ y by linarith)
  have extra : 0 ≤ 1 / (2 * Real.log y) * (8 / (y + 1)) :=
    mul_nonneg hp.le (div_nonneg (by norm_num) (by linarith))
  linarith only [hb, extra, (reciprocal_log hx).2, log_step hx hy, log_loss lo]

theorem doubling_gain {C : ℝ} (rs : ProductEstimate C) {k : ℕ} (hk : 7000 ≤ k) :
    abundancy k + 1 < abundancy (2 * k - 1) := by
  let m := 2 * k - 1
  have large : 13999 ≤ m := by unfold m; omega
  have hx : (7000 : ℝ) ≤ k := by exact_mod_cast hk
  have hy : (m : ℝ) = 2 * k - 1 := by unfold m; rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have hC : 0 < C := by linarith [rs.1]
  have nonneg : (0 : ℝ) ≤ 1 - 8 / (m + 1 : ℝ) := by
    have : (13999 : ℝ) ≤ m := by exact_mod_cast large
    exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))
  calc
    _ ≤ C * (Real.log k + 1 / (2 * Real.log k)) + 1 := by
      exact add_le_add_left ((comparison (show 2 ≤ k by omega)).2.trans
        (rs.2 k (by omega)).2) _
    _ < C * ((Real.log k + 1 / (2 * Real.log k)) + 0.567) := by linarith [rs.1]
    _ ≤ C * ((Real.log m - 1 / (2 * Real.log m)) * (1 - 8 / (m + 1 : ℝ))) :=
      mul_le_mul_of_nonneg_left (gain hx hy) hC.le
    _ ≤ mertens m * (1 - 8 / (m + 1 : ℝ)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (rs.2 m (by omega)).1 nonneg
    _ ≤ _ := (comparison (show 2 ≤ m by omega)).1

/-! ## Least thresholds -/

private lemma by_hit (n k : ℕ) (lo : 0 < k) (hi : k ≤ 8100)
    (h : hits n k) (e : ¬ hits n (k - 1)) : Threshold n k := by
  refine ⟨(reaches_iff lo).mpr ((hits_iff n hi).mp h), ?_⟩
  intro u hu
  by_contra! gt
  apply e
  exact (hits_iff n (show k - 1 ≤ 8100 by omega)).mpr
    (((reaches_iff hu.1).mp hu).trans (mono (show u ≤ k - 1 by omega)))

private def table (n : ℕ) : ℕ :=
  [0, 1, 3, 5, 9, 14, 23, 43, 79, 149, 263, 461, 823, 1451, 2549, 4483, 7879].getD n 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
private lemma small {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 16) : Threshold n (table n) := by
  interval_cases n <;> apply by_hit <;> decide +kernel

private lemma small_step {n : ℕ} (lo : 2 ≤ n) (hi : n < 16) :
    table (n + 1) < 2 * table n := by
  interval_cases n <;> decide

/-- The next threshold exists and is strictly below twice the current one. -/
theorem next_threshold {C : ℝ} (rs : ProductEstimate C) {n k : ℕ}
    (hn : 2 ≤ n) (h : Threshold n k) :
    ∃ l, Threshold (n + 1) l ∧ l < 2 * k := by
  by_cases hi : n < 16
  · have e := IsLeast.unique h (small hn hi.le)
    exact ⟨_, small (n := n + 1) (by omega) hi, e.symm ▸ small_step hn hi⟩
  have hk : 0 < k := h.1.1
  have en := (reaches_iff hk).mp h.1
  have bound : 7879 ≤ k := by
    have t := small (n := 16) (by decide) le_rfl
    exact t.2 (show Reaches 16 k from (reaches_iff hk).mpr (le_trans
      (by exact_mod_cast (show 16 ≤ n by omega) : ((16 : ℕ) : ℝ) ≤ n) en))
  have e : Reaches (n + 1) (2 * k - 1) := by
    rw [reaches_iff (by omega), Nat.cast_add, Nat.cast_one]
    exact (add_le_add_left en 1).trans (doubling_gain rs (by omega : 7000 ≤ k)).le
  classical
  have ex : ∃ l, Reaches (n + 1) l := ⟨_, e⟩
  exact ⟨Nat.find ex, ⟨Nat.find_spec ex, fun _ a => Nat.find_min' ex a⟩,
    lt_of_le_of_lt (Nat.find_min' ex e) (by omega)⟩

theorem threshold_exists {C : ℝ} (rs : ProductEstimate C) {n : ℕ} (hn : 2 ≤ n) :
    ∃ k, Threshold n k := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨_, small le_rfl (by decide)⟩
  | succ n h ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨l, hl, _⟩ := next_threshold rs h hk
    exact ⟨l, hl⟩

/-- Cloitre's strict inequality from the explicit Mertens product bounds. -/
theorem strict_doubling {C : ℝ} (rs : ProductEstimate C) {n k l : ℕ}
    (hn : 2 ≤ n) (hk : Threshold n k) (hl : Threshold (n + 1) l) : l < 2 * k := by
  obtain ⟨_, h, e⟩ := next_threshold rs hn hk
  exact (IsLeast.unique h hl) ▸ e

end FactorialThreshold
