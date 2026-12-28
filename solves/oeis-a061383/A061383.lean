import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Nth
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Integral averages of decimal digits

A061383 contains zero and all positive integers whose decimal digit count
divides their digit sum. Two exponential weights bound the counts of the
two tails, since no integer lies strictly between four and five.
-/

namespace IntegralMean

open Finset Filter Topology

def digitSum (n : ℕ) := (Nat.digits 10 n).sum

def Good (n : ℕ) : Prop := (Nat.digits 10 n).length ∣ digitSum n

instance : DecidablePred Good := fun _ => by unfold Good; infer_instance

theorem zero : Good 0 := by decide

theorem infinite : (Set.ofPred Good).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro k
  let n := Nat.ofDigits 10 (List.replicate (k + 1) 1)
  have digits : Nat.digits 10 n = List.replicate (k + 1) 1 := by
    unfold n
    apply Nat.digits_ofDigits _ (by decide)
    · intro d h
      simp at h
      omega
    · intro h
      rw [List.getLast_replicate]
      decide
  refine ⟨n, ?_, ?_⟩
  · change Good n
    simp [Good, digitSum, digits, List.sum_replicate]
  · have large := (Nat.lt_digits_length_iff (by decide : 1 < 10) n (k := k)).mp
      (by simp [digits])
    exact lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1 < 10)) large

/-- The offset in A061383 is zero. -/
noncomputable def term (n : ℕ) := Nat.nth Good n

theorem valid (n : ℕ) : Good (term n) := Nat.nth_mem_of_infinite infinite n

private lemma digit_step (n j : ℕ) (hj : j < 10) :
    digitSum (n * 10 + j) = digitSum n + j := by
  by_cases h : n * 10 + j = 0
  · simp [show n = 0 by omega, show j = 0 by omega]
  unfold digitSum
  rw [Nat.digits_def' (by decide : 1 < 10) (by omega : 0 < n * 10 + j),
    show (n * 10 + j) % 10 = j by omega, show (n * 10 + j) / 10 = n by omega,
    List.sum_cons, add_comm]

private lemma blocks (N : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (N * 10), f i = ∑ i ∈ range N, ∑ j ∈ range 10, f (i * 10 + j) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ _ N, Nat.succ_mul, sum_range_add, ih]

private def polynomial (x : ℝ) := ∑ j ∈ range 10, x ^ j

theorem moment (x : ℝ) (k : ℕ) :
    ∑ i ∈ range (10 ^ k), x ^ digitSum i = polynomial x ^ k := by
  induction k with
  | zero => simp [digitSum]
  | succ k ih =>
    rw [pow_succ, blocks, pow_succ, ← ih, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [polynomial, mul_sum]
    exact sum_congr rfl fun j hj => by rw [digit_step i j (mem_range.mp hj), pow_add]

private noncomputable def weight (k n : ℕ) : ℝ :=
  (16 / 17 : ℝ) ^ digitSum n / ((16 / 17 : ℝ) ^ 4) ^ k +
  (17 / 16 : ℝ) ^ digitSum n / ((17 / 16 : ℝ) ^ 5) ^ k

private lemma dominates {k n : ℕ} (len : (Nat.digits 10 n).length = k) (ok : Good n) :
    1 ≤ weight k n := by
  obtain ⟨d, hd⟩ := ok
  rw [len] at hd
  unfold weight
  rcases le_or_gt d 4 with h | h
  · refine le_add_of_le_of_nonneg ((one_le_div (by positivity)).mpr ?_) (by positivity)
    rw [← pow_mul, hd, mul_comm 4]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_le_mul_left k h)
  · refine le_add_of_nonneg_of_le (by positivity) ((one_le_div (by positivity)).mpr ?_)
    rw [← pow_mul, hd, mul_comm 5]
    exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left k h)

private lemma moment_bound (k : ℕ) :
    ∑ n ∈ range (10 ^ k), weight k n ≤ 2 * (9.85 : ℝ) ^ k := by
  unfold weight
  have factor (f : ℕ → ℝ) (d : ℝ) :
      ∑ n ∈ range (10 ^ k), f n / d = (∑ n ∈ range (10 ^ k), f n) / d := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [sum_add_distrib, factor, factor, moment, moment, ← div_pow, ← div_pow, two_mul]
  have lo : polynomial (16 / 17) / ((16 / 17 : ℝ) ^ 4) ≤ 9.85 := by
    norm_num [polynomial, sum_range_succ]
  have hi : polynomial (17 / 16) / ((17 / 16 : ℝ) ^ 5) ≤ 9.85 := by
    norm_num [polynomial, sum_range_succ]
  exact add_le_add (pow_le_pow_left₀ (by unfold polynomial; positivity) lo k)
    (pow_le_pow_left₀ (by unfold polynomial; positivity) hi k)

/-- Number of good integers in a single decimal length, with no leading zeros. -/
def layer (k : ℕ) := (range (10 ^ k)).filter fun n => Good n ∧ (Nat.digits 10 n).length = k

theorem layer_bound (k : ℕ) : ((layer k).card : ℝ) ≤ 2 * (9.85 : ℝ) ^ k := by
  calc
    _ = ∑ _ ∈ layer k, (1 : ℝ) := by simp
    _ ≤ ∑ i ∈ layer k, weight k i := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨_, ok, len⟩ := mem_filter.mp hi
      exact dominates len ok
    _ ≤ ∑ i ∈ range (10 ^ k), weight k i := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      intros
      unfold weight
      positivity
    _ ≤ _ := moment_bound k

theorem count_bound (k : ℕ) : (Nat.count Good (10 ^ k) : ℝ) ≤ 3 * (9.85 : ℝ) ^ k := by
  induction k with
  | zero =>
    have h := Nat.count_le Good (n := 10 ^ 0)
    norm_num
    exact_mod_cast show Nat.count Good 1 ≤ 3 by norm_num at h; omega
  | succ k ih =>
    have split : Nat.count Good (10 ^ (k + 1)) ≤ Nat.count Good (10 ^ k) +
        (layer (k + 1)).card := by
      rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      refine le_trans (card_le_card ?_) (card_union_le _ _)
      intro n hn
      obtain ⟨bound, ok⟩ := mem_filter.mp hn
      by_cases short : n < 10 ^ k
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr short, ok⟩)
      have lo := (Nat.lt_digits_length_iff (by decide : 1 < 10) n).mpr (le_of_not_gt short)
      have hi := (Nat.digits_length_le_iff (by decide : 1 < 10) n).mpr (mem_range.mp bound)
      exact mem_union_right _ (mem_filter.mpr ⟨bound, ok, by omega⟩)
    refine (Nat.cast_le (α := ℝ) |>.mpr split).trans ?_
    rw [Nat.cast_add]
    refine (add_le_add ih (layer_bound _)).trans ?_
    rw [pow_succ]
    linarith [show (0 : ℝ) ≤ 9.85 ^ k by positivity]

noncomputable def width (n : ℕ) := (Nat.digits 10 (term n)).length

theorem lower (n : ℕ) : n ≤ term n := (Nat.nth_strictMono infinite).id_le n

private lemma depth (n : ℕ) : term n < 10 ^ width n :=
  (Nat.digits_length_le_iff (by decide) _).mp le_rfl

private lemma grows : Tendsto width atTop atTop := by
  refine tendsto_atTop.2 fun j => ?_
  filter_upwards [eventually_ge_atTop (10 ^ j)] with n hn
  exact ((Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr (hn.trans (lower n))).le

theorem estimate (p n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) * (Real.log n) ^ p / term n ≤
      30 * (Real.log 10) ^ p * ((width n : ℝ) ^ p * (0.985 : ℝ) ^ width n) := by
  have hp : 1 ≤ term n := hn.trans (lower n)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have counted : Nat.count Good (term n) = n := Nat.count_nth (fun hf => (infinite hf).elim)
  have index : (n : ℝ) ≤ 3 * (9.85 : ℝ) ^ width n := by
    apply le_trans _ (count_bound _)
    exact_mod_cast counted.symm.le.trans (Nat.count_monotone Good (depth n).le)
  have logbound : Real.log n ≤ (width n : ℝ) * Real.log 10 := by
    rw [← Real.log_pow]
    exact Real.log_le_log hn0 (by exact_mod_cast (lower n).trans (depth n).le)
  have base : (10 : ℝ) ^ width n / 10 ≤ (term n : ℝ) := by
    rw [div_le_iff₀ (by norm_num), mul_comm]
    exact_mod_cast Nat.base_pow_length_digits_le 10 _ (by decide) (by omega : term n ≠ 0)
  calc
    _ ≤ (3 * (9.85 : ℝ) ^ width n) * ((width n : ℝ) * Real.log 10) ^ p /
        ((10 : ℝ) ^ width n / 10) :=
      div_le_div₀ (by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 10); positivity)
        (mul_le_mul index (pow_le_pow_left₀ (Real.log_nonneg hn') logbound _)
          (pow_nonneg (Real.log_nonneg hn') _) (by positivity)) (by positivity) base
    _ = _ := by
      rw [show (0.985 : ℝ) = 9.85 / 10 by norm_num, div_pow, mul_pow]
      ring

/-- In particular the proposed n log n upper scale is too small. -/
theorem faster (p : ℕ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (Real.log n) ^ p / term n) atTop (𝓝 0) := by
  have step := (tendsto_pow_const_mul_const_pow_of_lt_one p
    (by norm_num : (0 : ℝ) ≤ 0.985) (by norm_num)).comp grows
  have vanishes := step.const_mul (30 * (Real.log 10) ^ p)
  rw [mul_zero] at vanishes
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds vanishes ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)
    exact div_nonneg (by positivity) (by positivity)
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact estimate p n hn

theorem question :
    Tendsto (fun n : ℕ => (n : ℝ) * Real.log n / term n) atTop (𝓝 0) := by
  simpa using faster 1

theorem eventually_exceeds (K : ℝ) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, K * ((n : ℝ) * (Real.log n) ^ p) < term n := by
  have lim := (faster p).const_mul K
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    eventually_ge_atTop 1] with n h hn
  have ht : (0 : ℝ) < term n := by exact_mod_cast (show 0 < term n from hn.trans (lower n))
  change K * ((n : ℝ) * (Real.log n) ^ p / term n) < 1 at h
  rwa [← mul_div_assoc, div_lt_iff₀ ht, one_mul] at h

end IntegralMean
