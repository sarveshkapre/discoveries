import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! # Periodically forced Fibonacci numbers (A081420)

Use index k for the source's k + 1, so the initial pair is at 0 and 1.
The coefficient is specified by the eventual floor remainder, independently
of the choice of a root in a table of quadratic equations.
-/

open Filter Real
open scoped Topology goldenRatio

namespace ForcedFibonacci

def value (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | k + 2 => value n (k + 1) + value n k + (k + 3) % n

noncomputable def coefficient (n : ℕ) : ℝ :=
  φ + 4 - n * φ^3 / (φ^n - 1)

noncomputable def remainder (n : ℕ) (r : ℝ) (k : ℕ) : ℤ :=
  (value n k : ℤ) - ⌊r * Nat.fib (k + 1)⌋

def Fits (n : ℕ) (r : ℝ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ᶠ k in atTop, remainder n r (k + m) = remainder n r k

variable {n : ℕ}

private noncomputable def mode (n k : ℕ) : ℝ :=
  value n (k + 1) - ψ * value n k

private lemma start (n : ℕ) : mode n 0 = φ := by
  simp [mode, value, one_sub_goldenRatio]

private lemma step (n k : ℕ) :
    mode n (k + 1) = φ * mode n k + ((k + 3) % n : ℕ) := by
  unfold mode
  rw [value]
  push_cast
  linear_combination -(value n (k + 1) : ℝ) * goldenRatio_add_goldenConj +
    (value n k : ℝ) * goldenRatio_mul_goldenConj

private lemma ramp {k : ℕ} (hk : k + 3 ≤ n) :
    mode n k + ((k : ℝ) + 4)*φ + 1 = (φ+4)*φ^(k + 1) := by
  induction k with
  | zero =>
    rw [start]
    push_cast
    linear_combination -goldenRatio_sq
  | succ k ih =>
    rw [step, Nat.mod_eq_of_lt (show k + 3 < n by omega), pow_succ φ (k + 1)]
    push_cast
    linear_combination φ * ih (by omega) - ((k : ℝ) + 4) * goldenRatio_sq

private lemma one_block (hn : 3 ≤ n) :
    mode n n - mode n 0 = coefficient n * (φ^(n + 1) - φ) := by
  have per : mode n n = φ^3 * mode n (n - 3) + φ + 2 := by
    have s0 := step n (n - 3)
    have s1 := step n (n - 2)
    have s2 := step n (n - 1)
    rw [show n - 3 + 1 = n - 2 by omega, show n - 3 + 3 = n by omega, Nat.mod_self] at s0
    rw [show n - 2 + 1 = n - 1 by omega, show n - 2 + 3 = 1 + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at s1
    rw [show n - 1 + 1 = n by omega, show n - 1 + 3 = 2 + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at s2
    push_cast at s0 s1 s2
    rw [s2, s1, s0]
    ring
  have h := ramp (show n - 3 + 3 ≤ n by omega)
  have pos : φ^n - 1 ≠ 0 := sub_ne_zero.mpr
    (one_lt_pow₀ one_lt_goldenRatio (by omega : n ≠ 0)).ne'
  have e : φ^3 * φ^(n - 3 + 1) = φ^(n + 1) := by rw [← pow_add]; congr 1; omega
  rw [Nat.cast_sub hn] at h
  push_cast at h
  have p : φ^4 + φ^3 - 2 = (φ+4)*φ := by
    linear_combination (φ^2 + 2*φ+2) * goldenRatio_sq
  rw [start, per, coefficient, show φ^(n + 1) - φ = (φ^n - 1)*φ by rw [pow_succ]; ring,
    sub_mul, ← mul_assoc (_ / _) (φ^n - 1), div_mul_cancel₀ _ pos]
  rw [pow_succ φ n] at e
  linear_combination φ^3 * h + (φ+4) * e - p

private lemma blocks (hn : 3 ≤ n) (k : ℕ) :
    mode n (k + n) - mode n k = coefficient n * (φ^(k + n + 1) - φ^(k + 1)) := by
  induction k with
  | zero => simpa using one_block hn
  | succ k ih =>
    rw [show k + 1 + n = k + n + 1 by omega, step, step,
      show k + n + 3 = k + 3 + n by omega, Nat.add_mod_right,
      pow_succ φ (k + n + 1), pow_succ φ (k + 1)]
    linear_combination φ * ih

private noncomputable def err (n k : ℕ) : ℝ :=
  value n k - coefficient n * Nat.fib (k + 1)

private lemma difference (hn : 3 ≤ n) (k : ℕ) :
    err n (k + n) - err n k = ψ^k * (err n n - err n 0) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e := blocks hn k
    unfold mode at e
    rw [show k + 1 + n = k + n + 1 by omega, pow_succ, mul_comm (ψ^k) ψ, mul_assoc, ← ih]
    unfold err
    linear_combination e - coefficient n * (fib_succ_sub_goldenConj_mul_fib (k + n + 1)) +
      coefficient n * (fib_succ_sub_goldenConj_mul_fib (k + 1))

private noncomputable def amplitude (n : ℕ) :=
  (err n n - err n 0) / (ψ^n - 1)

private noncomputable def base (n k : ℕ) := err n k - ψ^k * amplitude n

private lemma small_conj : |ψ| < 1 :=
  abs_lt.mpr ⟨neg_one_lt_goldenConj, goldenConj_neg.trans zero_lt_one⟩

private lemma cyclic (hn : 3 ≤ n) (k : ℕ) : base n (k + n) = base n k := by
  have e : ψ^n - 1 ≠ 0 := by
    have h := pow_lt_one₀ (abs_nonneg ψ) small_conj (show n ≠ 0 by omega)
    rw [← abs_pow] at h
    linarith [(abs_lt.mp h).2]
  have eq : (ψ^n - 1) * amplitude n = err n n - err n 0 := by
    rw [amplitude, mul_div_cancel₀ _ e]
  unfold base
  rw [pow_add]
  linear_combination difference hn k - ψ^k * eq

/-- The exact real remainder is a periodic part plus one decaying mode. -/
theorem expansion (hn : 3 ≤ n) :
    ∃ (u : ℕ → ℝ) (d : ℝ), (∀ k, u (k + n) = u k) ∧
      ∀ k, (value n k : ℝ) = coefficient n * Nat.fib (k + 1) + u k + ψ^k * d := by
  refine ⟨base n, amplitude n, cyclic hn, fun k => ?_⟩
  unfold base err
  ring

private lemma reduce_index {X : Type} {u : ℕ → X} (h : ∀ k, u (k + n) = u k) (k : ℕ) :
    u (k % n) = u k := by
  have go (j : ℕ) : u (k % n + n * j) = u (k % n) := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.mul_succ, ← add_assoc, h, ih]
  simpa only [Nat.mod_add_div] using (go (k / n)).symm

private lemma round_tail (s d : ℝ) : ∀ᶠ k : ℕ in atTop,
    ⌈s + ψ^k * d⌉ = if 0 < ψ^k * d then ⌊s⌋+1 else ⌈s⌉ := by
  have lim : Tendsto (fun k : ℕ => s + ψ^k * d) atTop (𝓝 s) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one small_conj).mul_const d).const_add s
  filter_upwards [lim.eventually_lt_const (Int.lt_floor_add_one s),
    lim.eventually_const_lt (show (⌈s⌉ : ℝ) - 1 < s by linarith [Int.ceil_lt_add_one s])]
    with k h₁ h₂
  split
  · apply Int.ceil_eq_iff.mpr
    push_cast
    constructor <;> linarith [Int.floor_le s]
  · exact Int.ceil_eq_iff.mpr ⟨h₂, by linarith [Int.le_ceil s]⟩

private lemma rounded (hn : 3 ≤ n) :
    ∀ᶠ k : ℕ in atTop, remainder n (coefficient n) k =
      if 0 < ψ^k * amplitude n then ⌊base n k⌋+1 else ⌈base n k⌉ := by
  have unif : ∀ᶠ k : ℕ in atTop, ∀ i : Fin n,
      ⌈base n i + ψ^k * amplitude n⌉ =
        if 0 < ψ^k * amplitude n then ⌊base n i⌋+1 else ⌈base n i⌉ :=
    eventually_all.mpr fun i => round_tail (base n i) _
  filter_upwards [unif] with k hk
  have e := hk ⟨k % n, Nat.mod_lt k (by omega)⟩
  simp only [reduce_index (cyclic hn) k] at e
  rw [← e, base, sub_add_cancel, err, sub_eq_neg_add, Int.ceil_add_natCast, Int.ceil_neg,
    remainder, sub_eq_neg_add]

/-- The integer remainder has eventual period 2n, possibly nonminimal. -/
theorem periodic (hn : 3 ≤ n) :
    ∀ᶠ k in atTop, remainder n (coefficient n) (k + 2 * n) = remainder n (coefficient n) k := by
  obtain ⟨j, hj⟩ := eventually_atTop.mp (rounded hn)
  filter_upwards [eventually_ge_atTop j] with k hk
  have same : 0 < ψ^(k + 2 * n) * amplitude n ↔ 0 < ψ^k * amplitude n := by
    rw [pow_add, mul_comm 2 n, pow_mul, mul_right_comm, mul_pos_iff_of_pos_right
      (sq_pos_of_ne_zero (pow_ne_zero n goldenConj_ne_zero))]
  rw [hj _ (by omega : j ≤ k + 2 * n), hj _ hk, if_congr same rfl rfl,
    show k + 2 * n = k + n + n by omega, cyclic hn, cyclic hn]

private lemma bounded {r : ℝ} (fit : Fits n r) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, |(value n k : ℝ) - r * Nat.fib (k + 1)| ≤ C := by
  obtain ⟨m, hm, h⟩ := fit
  obtain ⟨t, ht⟩ := eventually_atTop.mp h
  let u (k : ℕ) : ℝ := |(remainder n r (t + k) : ℝ)|
  have per (k : ℕ) : u (k + m) = u k := by
    unfold u
    rw [← add_assoc, ht _ (by omega)]
  obtain ⟨C, hC⟩ := (Set.finite_range (fun i : Fin m => u i.val)).bddAbove
  refine ⟨C + 1, ?_⟩
  filter_upwards [eventually_ge_atTop t] with k hk
  have b : u ((k - t) % m) ≤ C := hC ⟨⟨_, Nat.mod_lt _ hm⟩, rfl⟩
  rw [reduce_index per] at b
  unfold u at b
  rw [Nat.add_sub_of_le hk, remainder] at b
  push_cast at b
  rw [abs_le] at b ⊢
  constructor <;> linarith [Int.floor_le (r * Nat.fib (k + 1)),
    Int.lt_floor_add_one (r * Nat.fib (k + 1))]

private lemma unique {r s : ℝ} (fr : Fits n r) (fs : Fits n s) : r = s := by
  obtain ⟨C, hC⟩ := bounded fr
  obtain ⟨D, hD⟩ := bounded fs
  by_contra ne
  have pos : 0 < |r - s| := abs_pos.mpr (sub_ne_zero.mpr ne)
  have large : ∀ᶠ k : ℕ in atTop, (C + D)/|r - s| < (k : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop ((C + D)/|r - s|))
  obtain ⟨k, a, b, big, lo⟩ :=
    (hC.and (hD.and (large.and (eventually_ge_atTop 5)))).exists
  have lower : ((C + D)/|r - s|) < (Nat.fib (k + 1) : ℝ) := lt_of_lt_of_le big
    (by exact_mod_cast (show k ≤ Nat.fib (k + 1) from
      (Nat.le_fib_self lo).trans Nat.fib_le_fib_succ))
  have h := abs_sub ((value n k : ℝ) - s * Nat.fib (k + 1)) ((value n k : ℝ) - r * Nat.fib (k + 1))
  rw [show (value n k : ℝ) - s * Nat.fib (k + 1) - (value n k - r * Nat.fib (k + 1)) =
    (r - s) * Nat.fib (k + 1) by ring, abs_mul, abs_of_nonneg (Nat.cast_nonneg (Nat.fib (k + 1)) : (0:ℝ) ≤ _)] at h
  linarith [(div_lt_iff₀ pos).mp lower]

theorem characterization (hn : 3 ≤ n) (r : ℝ) : Fits n r ↔ r = coefficient n := by
  have fit : Fits n (coefficient n) := ⟨2 * n, by omega, periodic hn⟩
  exact ⟨fun h => unique h fit, fun e => e.symm ▸ fit⟩

theorem limit : Tendsto coefficient atTop (𝓝 ((9 + Real.sqrt 5) / 2)) := by
  have a := tendsto_pow_const_div_const_pow_of_one_lt 1 one_lt_goldenRatio
  have b := tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr goldenRatio_pos.le)
    (inv_lt_one_of_one_lt₀ one_lt_goldenRatio)
  have c := (a.mul_const (φ^3)).div (b.const_sub 1) (by norm_num : (1:ℝ) - 0 ≠ 0)
  have d := c.const_sub (φ + 4)
  rw [zero_mul, zero_div, sub_zero] at d
  rw [show (9 + Real.sqrt 5) / 2 = φ + 4 by unfold Real.goldenRatio; ring]
  apply d.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have nz : φ^n ≠ 0 := pow_ne_zero _ goldenRatio_ne_zero
  simp only [coefficient, Pi.div_apply, pow_one, inv_pow]
  congr 1
  rw [div_mul_eq_mul_div, show 1 - (φ^n)⁻¹ = (φ^n - 1) / φ^n by
    rw [sub_div, div_self nz, one_div], div_div_div_cancel_right₀ nz]

theorem cloitre (r : ℕ → ℝ) (h : ∀ n, 3 ≤ n → Fits n (r n)) :
    Tendsto r atTop (𝓝 ((9 + Real.sqrt 5) / 2)) := by
  apply limit.congr'
  filter_upwards [eventually_ge_atTop 3] with n hn
  exact ((characterization hn _).mp (h n hn)).symm

/-- The other root of the signed quadratic obtained by conjugation. -/
noncomputable def conjugate (n : ℕ) : ℝ := ψ + 4 - n * ψ^3 / (ψ^n - 1)

theorem larger_root : ∀ᶠ n in atTop,
    IsGreatest {x : ℝ | 0 < x ∧ (x - coefficient n) * (x - conjugate n) = 0}
      (coefficient n) := by
  filter_upwards [limit.eventually_const_lt
      (show 4 < (9 + Real.sqrt 5) / 2 by linarith [Real.sqrt_nonneg 5]),
    eventually_gt_atTop 0] with n h hn
  have neg : ψ^n - 1 < 0 := by
    have e := pow_lt_one₀ (abs_nonneg ψ) small_conj (by omega : n ≠ 0)
    rw [← abs_pow] at e
    linarith [(abs_lt.mp e).2]
  have hψ := goldenConj_neg
  have pos : 0 < n * ψ^3 / (ψ^n - 1) := by
    apply div_pos_of_neg_of_neg _ neg
    exact mul_neg_of_pos_of_neg (by positivity) (by
      rw [show ψ^3 = ψ^2 * ψ by ring]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero goldenConj_ne_zero) hψ)
  refine ⟨⟨by linarith, by simp⟩, ?_⟩
  rintro x ⟨_, e⟩
  rcases mul_eq_zero.mp e with e | e
  · exact (sub_eq_zero.mp e).le
  · unfold conjugate at e
    linarith

end ForcedFibonacci
