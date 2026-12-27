import Growth.Discount
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# The cost of matching equal birth ranks

An elementary comparison handles both uniform and affine birth rates.
At slope/k the discounted sum dominates a harmonic series. Above it
Bernoulli's inequality compares the kth power with a single process at
k times the discount, where the telescope already gives summability.
-/

open Real Finset Filter
open scoped Topology
noncomputable section
namespace PA.BirthRate

variable (f : BirthRate) {k : ℕ} {s t : ℝ}

/-- Canonical discounted offspring. Use this sum only where it converges. -/
def canonical (k : ℕ) (s : ℝ) : ℝ := ∑' i : ℕ, f.birth s (i+1) ^ k

theorem birth_positive (hs : 0 ≤ s) (n : ℕ) : 0 < f.birth s n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => have := f.rate_pos n; rw [birth]; positivity

theorem birth_strict (hs : 0 ≤ s) (ht : s < t) (n : ℕ) :
    f.birth t (n+1) < f.birth s (n+1) := by
  have a : ∀ n, f.birth t n ≤ f.birth s n →
      f.birth t (n+1) < f.birth s (n+1) := by
    intro i h
    have hr := f.rate_pos i
    rw [birth, birth]
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos h
      (div_lt_div_of_pos_left hr (by positivity) (by linarith))
      (by have := hs.trans ht.le; positivity) (f.birth_positive hs _)
  induction n with
  | zero => exact a 0 le_rfl
  | succ n ih => exact a _ ih.le

theorem birth_cont (n : ℕ) : ContinuousOn (fun t => f.birth t n) (Set.Ici 0) := by
  induction n with
  | zero => exact continuousOn_const
  | succ n ih =>
    simp only [birth]
    apply ih.mul
    exact continuousOn_const.div (continuousOn_const.add continuousOn_id) fun x h =>
      (add_pos_of_pos_of_nonneg (f.rate_pos n) h).ne'

private theorem strict_power {x : ℝ} (hx : 0 < x) (hk : 2 ≤ k) :
    1 + (k:ℝ) * x < (1+x)^k := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h := one_add_mul_le_pow (by linarith : -2 ≤ x) l
  rw [pow_add]
  push_cast
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  have a : 0 < (2 * (l:ℝ) + 1) * x^2 + (l:ℝ) * x^3 := by positivity
  linarith only [a]

private theorem factor {r : ℝ} (hr : 0 < r) (hs : 0 < s) (hk : 2 ≤ k) :
    (r/(r+s))^k < r/(r+k*s) := by
  have e (x : ℝ) (hx : 0 < x) : r/(r+x) = (1+x/r)⁻¹ := by field_simp
  have h := strict_power (div_pos hs hr) hk
  have : 0 < k := by omega
  rw [e _ hs, e _ (by positivity), inv_pow, mul_div_assoc]
  exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr h

theorem birth_power (hs : 0 < s) (hk : 2 ≤ k) (n : ℕ) :
    f.birth s (n+1)^k < f.birth (k*s) (n+1) := by
  have h : ∀ j, f.birth s j ^ k ≤ f.birth (k*s) j →
      f.birth s (j+1)^k < f.birth (k*s) (j+1) := by
    intro j hj
    have hr := f.rate_pos j
    have hp := f.birth_positive hs.le j
    rw [birth, birth, mul_pow]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_left (factor hr hs hk) (by positivity)) ?_
    exact mul_le_mul_of_nonneg_right hj (by positivity)
  induction n with
  | zero => exact h 0 (by simp [birth])
  | succ n ih => exact h _ ih.le

theorem birth_sum (hs : f.b < s) : Summable fun i => f.birth s (i+1) := by
  refine summable_of_sum_le (fun _ => (f.birth_pos hs _).le) (c := f.price s) ?_
  intro u
  obtain ⟨m, hu⟩ := exists_nat_subset_range u
  exact (sum_le_sum_of_subset_of_nonneg hu fun _ _ _ => (f.birth_pos hs _).le).trans
    (f.sum_birth_le hs m)

theorem canonical_sum (hk : 2 ≤ k) (hs : f.b < k*s) :
    Summable fun i => f.birth s (i+1)^k := by
  have hp : 0 < s := pos_of_mul_pos_right (f.slope.trans_lt hs) (Nat.cast_nonneg _)
  exact Summable.of_nonneg_of_le (fun i => pow_nonneg (f.birth_positive hp.le _).le _)
    (fun i => (f.birth_power hp hk i).le) (f.birth_sum hs)

theorem canonical_lt (hk : 2 ≤ k) (hs : f.b < k*s) : f.canonical k s < f.price (k*s) := by
  have hp : 0 < s := pos_of_mul_pos_right (f.slope.trans_lt hs) (Nat.cast_nonneg _)
  exact ((f.canonical_sum hk hs).tsum_lt_tsum (fun i => (f.birth_power hp hk i).le)
    (f.birth_power hp hk 0) (f.birth_sum hs)).trans_le
    ((f.birth_sum hs).tsum_le_of_sum_range_le (f.sum_birth_le hs))

theorem canonical_strict (hk : 2 ≤ k) (hs : f.b < k*s) (ht : s < t) :
    f.canonical k t < f.canonical k s := by
  have hp : 0 < s := pos_of_mul_pos_right (f.slope.trans_lt hs) (Nat.cast_nonneg _)
  have h (i : ℕ) : f.birth t (i+1) ^ k < f.birth s (i+1) ^ k :=
    pow_lt_pow_left₀ (f.birth_strict hp.le ht i) (f.birth_positive (hp.trans ht).le _).le
      (by omega)
  exact (f.canonical_sum hk (hs.trans (mul_lt_mul_of_pos_left ht
    (Nat.cast_pos.mpr (by omega))))).tsum_lt_tsum (fun i => (h i).le) (h 0)
    (f.canonical_sum hk hs)

theorem canonical_cont (hk : 2 ≤ k) (hs : f.b < k*s) :
    ContinuousOn (f.canonical k) (Set.Ici s) := by
  have hp : 0 < s := pos_of_mul_pos_right (f.slope.trans_lt hs) (Nat.cast_nonneg _)
  refine continuousOn_tsum (f := fun i t => f.birth t (i+1)^k)
    (fun i => ((f.birth_cont _).mono (Set.Ici_subset_Ici.mpr hp.le)).pow _) (f.canonical_sum hk hs)
    ?_
  intro i x hx
  have le : s ≤ x := hx
  have nonneg := (f.birth_positive (hp.le.trans le) (i+1)).le
  rw [Real.norm_of_nonneg (pow_nonneg nonneg _)]
  rcases le.eq_or_lt with rfl | lt
  · exact le_rfl
  · exact pow_le_pow_left₀ nonneg (f.birth_strict hp.le lt _).le _

end PA.BirthRate
