import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The logarithmic order of the self-generated sequence A364090

Wagner Martins starts with two ones and uses the i-th term as both a
step size and a number of steps. We include the unfinished block in a
Cauchy estimate. A lower bound for the growth then contracts the index
of the active block enough to give the matching upper exponent.
-/

namespace AddBlocks

open Finset Filter Topology Real

/-- Number of steps through the first b blocks. Terms are numbered from one. -/
def steps (f : ℕ → ℕ) (b : ℕ) := ∑ i ∈ range b, f (i + 1)

/-- Steps already taken in block i+1 after the two seeds and t increments. -/
def used (f : ℕ → ℕ) (t i : ℕ) := min (t - steps f i) (f (i + 1))

def gain (f : ℕ → ℕ) (t b : ℕ) :=
  ∑ i ∈ range b, used f t i * f (i + 1)

/-- The entry at position n. Only the first n−2 blocks can contribute,
so all values consulted have smaller indices. Index zero is a dummy. -/
def a (n : ℕ) : ℕ :=
  1 + gain (fun i => if _ : i < n then a i else 1) (n - 2) (n - 2)
termination_by n

theorem formula (n : ℕ) : a n = 1 + gain a (n - 2) (n - 2) := by
  rw [a]
  congr 1
  unfold gain
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  have h : i + 1 < n := by omega
  simp only [used, steps, dif_pos h]
  have e : (∑ j ∈ range i, if _ : j + 1 < n then a (j + 1) else 1) =
      ∑ j ∈ range i, a (j + 1) := by
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    exact dif_pos (by omega)
  rw [e]

theorem seeds : a 1 = 1 ∧ a 2 = 1 := by
  rw [formula 1, formula 2]
  simp [gain]

theorem positive (n : ℕ) : 0 < a n := by rw [formula]; omega

theorem cover (b : ℕ) : b ≤ steps a b := by
  simpa [steps] using sum_le_sum (s := range b) (f := fun _ => 1)
    (g := fun i => a (i + 1)) fun i _ => positive (i + 1)

theorem steps_mono : Monotone (steps a) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) (by intros; omega)

theorem mass (t b : ℕ) : ∑ i ∈ range b, used a t i = min t (steps a b) := by
  induction b with
  | zero => simp [steps]
  | succ b ih =>
    rw [sum_range_succ, ih, used]
    unfold steps
    rw [sum_range_succ]
    omega

theorem stop {t b : ℕ} (h : t ≤ steps a b) :
    a (t + 2) = 1 + gain a t b := by
  have aux : ∀ k l, t ≤ steps a k → k ≤ l → gain a t k = gain a t l := by
    intro k l hk le
    unfold gain
    refine sum_subset (range_mono le) fun i _ hi => ?_
    have he := hk.trans (steps_mono (le_of_not_gt (mt mem_range.mpr hi)))
    simp [used, Nat.sub_eq_zero_of_le he]
  rw [formula, Nat.add_sub_cancel]
  rcases le_total t b with le | le
  · rw [aux t b (cover t) le]
  · rw [aux b t h le]

theorem increasing : Monotone a := by
  intro n m h
  rw [formula n, formula m]
  apply Nat.add_le_add_left
  unfold gain
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.sub_le_sub_right h 2)) (by intros; omega))
  refine sum_le_sum fun i _ => Nat.mul_le_mul_right _ ?_
  exact min_le_min (Nat.sub_le_sub_right (Nat.sub_le_sub_right h _) _) le_rfl

lemma filled {b t : ℕ} (h : steps a b ≤ t) :
    gain a t b = ∑ i ∈ range b, a (i + 1) ^ 2 := by
  unfold gain
  refine sum_congr rfl fun i hi => ?_
  have h' := (steps_mono (show i + 1 ≤ b from mem_range.mp hi)).trans h
  unfold steps at h'
  rw [sum_range_succ] at h'
  rw [used, min_eq_right (by unfold steps; omega), sq]

/-- The literal construction rule, including both ends of each block. -/
theorem block (b h : ℕ) (hh : h ≤ a (b + 1)) :
    a (steps a b + h + 2) = a (steps a b + 2) + h * a (b + 1) := by
  have eq : steps a (b + 1) = steps a b + a (b + 1) := sum_range_succ _ _
  rw [stop (b := b + 1) (by rw [eq]; omega), stop (b := b) le_rfl]
  have eg (t : ℕ) : gain a t (b + 1) = gain a t b + used a t b * a (b + 1) :=
    sum_range_succ _ _
  rw [eg, filled (Nat.le_add_right ..), filled le_rfl, used, Nat.add_sub_cancel_left,
    min_eq_left hh, add_assoc]

lemma current {n : ℕ} (hn : 2 < n) :
    ∃ j, 0 < j ∧ j < n ∧ steps a (j - 1) < n - 2 ∧ n - 2 ≤ steps a j := by
  have ex : ∃ b, n - 2 ≤ steps a b := ⟨_, cover (n - 2)⟩
  have hs := Nat.find_spec ex
  have hu := Nat.find_min' ex (cover (n - 2))
  have hj : 0 < Nat.find ex := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hs
    simp [steps] at hs
    omega
  exact ⟨_, hj, by omega, lt_of_not_ge (Nat.find_min ex (by omega)), hs⟩

lemma sandwich {n j : ℕ} (hn : 2 < n) (h : n - 2 ≤ steps a j) :
    n ^ 2 ≤ 9 * j * a n ∧ a n ≤ n * a j := by
  let t := n - 2
  have he : a n = 1 + gain a t j := by simpa [Nat.sub_add_cancel hn.le] using stop h
  have hm : ∑ i ∈ range j, used a t i = t := (mass t j).trans (min_eq_left h)
  constructor
  · have c := sum_mul_sq_le_sq_mul_sq (range j) (fun _ => 1) (used a t)
    simp only [one_mul, one_pow, sum_const, card_range, smul_eq_mul, mul_one, hm] at c
    have g : (∑ i ∈ range j, used a t i ^ 2) ≤ gain a t j := by
      refine sum_le_sum fun i _ => ?_
      rw [sq]
      exact Nat.mul_le_mul_left _ (min_le_right ..)
    calc
      n ^ 2 ≤ (3 * t) ^ 2 := Nat.pow_le_pow_left (by unfold t; omega) _
      _ = 9 * t ^ 2 := by ring
      _ ≤ 9 * (j * a n) :=
        Nat.mul_le_mul_left _ (c.trans (Nat.mul_le_mul_left _ (g.trans (by omega))))
      _ = _ := by ring
  · have u : gain a t j ≤ t * a j := by
      conv_rhs => rw [← hm, sum_mul]
      exact sum_le_sum fun i hi => Nat.mul_le_mul_left _ (increasing (mem_range.mp hi))
    have p := positive j
    have l : t + 1 ≤ n := by unfold t; omega
    have z := Nat.mul_le_mul_right (a j) l
    rw [add_mul, one_mul] at z
    omega

lemma half {n j : ℕ} (hj : 2 ≤ j) (hs : steps a (j - 1) < n - 2) :
    j * a (j / 2) ≤ 2 * n := by
  let k := j / 2
  have e : j - 1 = (k - 1) + (j - k) := by unfold k; omega
  have l : (j - k) * a k ≤ steps a (j - 1) := by
    rw [e, steps, sum_range_add]
    apply le_add_left
    calc
      _ = ∑ _ ∈ range (j - k), a k := by simp
      _ ≤ _ := sum_le_sum fun i _ => increasing (by omega)
  calc
    _ ≤ (2 * (j - k)) * a k := Nat.mul_le_mul_right _ (by unfold k; omega)
    _ ≤ _ := by rw [mul_assoc]; omega

lemma log_estimates {n j : ℕ} (hn : 2 < n) (hj : 0 < j) (h : n - 2 ≤ steps a j) :
    2 * log n ≤ 8 + log j + log (a n) ∧ log (a n) ≤ log n + log (a j) := by
  obtain ⟨hl, hu⟩ := sandwich hn h
  have pn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have pj : (0 : ℝ) < j := by exact_mod_cast hj
  have pa : (0 : ℝ) < a n := by exact_mod_cast positive n
  have pb : (0 : ℝ) < a j := by exact_mod_cast positive j
  have l := log_le_log (by positivity) (show (n : ℝ) ^ 2 ≤ 9 * j * a n by exact_mod_cast hl)
  have u := log_le_log pa (show (a n : ℝ) ≤ n * (a j : ℝ) by exact_mod_cast hu)
  rw [log_pow, log_mul (by positivity) pa.ne', log_mul (by norm_num) pj.ne'] at l
  rw [log_mul pn.ne' pb.ne'] at u
  exact ⟨by push_cast at l; linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)], u⟩

open scoped goldenRatio

/-- The lower estimate at a smaller argument controls the index of the block. -/
lemma shrink {n j : ℕ} (hj : j < n) (hs : steps a (j - 1) < n - 2)
    (ih : ∀ k < n, φ * log k ≤ log (a k) + 32) :
    (φ + 1) * log j ≤ log n + 37 := by
  by_cases h : j ≤ 1
  · interval_cases j <;> simp <;> linarith [log_natCast_nonneg n]
  let k := j / 2
  have pk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by unfold k; omega)
  have pj : (0 : ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  have pn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have pa : (0 : ℝ) < a k := by exact_mod_cast positive k
  have l := log_le_log pj (show (j : ℝ) ≤ 3 * (k : ℝ) by
    exact_mod_cast (show j ≤ 3 * k by unfold k; omega))
  have u := log_le_log (by positivity) (show (j : ℝ) * a k ≤ 2 * (n : ℝ) by
    exact_mod_cast half (by omega : 2 ≤ j) hs)
  rw [log_mul (by norm_num) pk.ne'] at l
  rw [log_mul pj.ne' pa.ne', log_mul (by norm_num) pn.ne'] at u
  have d : log j ≤ log k + 2 := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith [mul_le_mul_of_nonneg_left d goldenRatio_pos.le, ih k (by unfold k; omega),
    goldenRatio_lt_two, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- A uniform lower estimate, with no loss in the exponent. -/
theorem lower (n : ℕ) : φ * log n ≤ log (a n) + 32 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : 2 < n
    · obtain ⟨j, hj, hlt, hs, he⟩ := current hn
      have u := shrink hlt hs ih
      have p : 3 / 2 < φ := by nlinarith [goldenRatio_sq, one_lt_goldenRatio]
      have v := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr goldenRatio_lt_two.le)
      have id : (2 - φ) * (φ + 1) = 1 := by linarith [goldenRatio_sq]
      rw [← mul_assoc, id, one_mul] at v
      linarith [(log_estimates hn hj he).1]
    · have q : log n ≤ 1 := by
        interval_cases n <;> simp
        linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [mul_le_mul_of_nonneg_left q goldenRatio_pos.le,
        goldenRatio_lt_two, log_natCast_nonneg (a n)]

private lemma log_grows : Tendsto (fun n : ℕ => log n) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- The extra exponent pays for a fixed error every time we pass to
the block index. No estimate for the size of the initial segment is needed. -/
theorem upper {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ n : ℕ, log (a n) ≤ (φ + ε) * log n + C := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((eventually_ge_atTop 3).and (log_grows.eventually (eventually_ge_atTop (74 / ε + 37))))
  refine ⟨log (a N), fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases le_total n N with h | h
    · have p : (0 : ℝ) < a n := by exact_mod_cast positive n
      exact (log_le_log p (by exact_mod_cast increasing h)).trans
        (le_add_of_nonneg_left (mul_nonneg (add_pos goldenRatio_pos hε).le
          (log_natCast_nonneg n)))
    obtain ⟨hn, hlog⟩ := hN n h
    obtain ⟨j, hj, hlt, hs, he⟩ := current hn
    have u := shrink hlt hs (fun k _ => lower k)
    have q : 2 * log j ≤ log n + 37 := by
      linarith [mul_le_mul_of_nonneg_right one_lt_goldenRatio.le (log_natCast_nonneg j)]
    have slack : 37 ≤ (log n - log j) * ε := by
      rw [← div_le_iff₀ hε]
      change 74 / ε + 37 ≤ log n at hlog
      rw [show (74 : ℝ) / ε = 2 * (37 / ε) by ring] at hlog
      linarith
    have v := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr one_lt_goldenRatio.le)
    have id : (φ - 1) * (φ + 1) = φ := by linarith [goldenRatio_sq]
    rw [← mul_assoc, id] at v
    linarith [ih j hlt, (log_estimates hn hj he).2, goldenRatio_lt_two]

/-- Martins's limit for OEIS A364090. -/
theorem exponent : Tendsto (fun n : ℕ => log (a n) / log n) atTop (𝓝 φ) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    filter_upwards [log_grows.eventually (eventually_gt_atTop (32 / (φ - b))),
      log_grows.eventually (eventually_gt_atTop 0)] with n h hp
    apply (lt_div_iff₀ hp).2
    linarith [(div_lt_iff₀ (sub_pos.mpr hb)).mp h, lower n]
  · intro b hb
    let ε := (b - φ) / 2
    have p : 0 < ε := by unfold ε; linarith
    obtain ⟨C, hC⟩ := upper p
    filter_upwards [log_grows.eventually (eventually_gt_atTop (C / ε)),
      log_grows.eventually (eventually_gt_atTop 0)] with n h hp
    apply (div_lt_iff₀ hp).2
    have h' := (div_lt_iff₀ p).mp h
    have h₂ := hC n
    unfold ε at h' h₂
    linarith

end AddBlocks
