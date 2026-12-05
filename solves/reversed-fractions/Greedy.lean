import Mathlib

open Filter Finset
open scoped Topology

namespace ReversedFractions

def denom : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | n + 2 => (denom (n + 1) ^ 2 + 1) * denom n

/-- Index zero here is index one in OEIS A081088. -/
def digit : ℕ → ℕ
  | 0 => 2
  | n + 1 => denom (n + 1) * denom n

/-- The reversed fraction `[0; a(n-1), …, a(0)]`, initialized by zero. -/
noncomputable def value (a : ℕ → ℕ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 / ((a n : ℝ) + value a n)

noncomputable def partialSum (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, value a (i + 1)

def Valid (a : ℕ → ℕ) : Prop :=
  (∀ n, 0 < a n) ∧ Tendsto (partialSum a) atTop (𝓝 1)

theorem denom_pos (n : ℕ) : 0 < denom n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · decide
    · decide
    · exact Nat.mul_pos (by omega) (ih n (by omega))

theorem denom_double (n : ℕ) : 2 * denom n ≤ denom (n + 1) := by
  cases n with
  | zero => decide
  | succ n =>
    rw [denom]
    have hn := denom_pos n
    have hnp := denom_pos (n + 1)
    nlinarith [Nat.one_le_iff_ne_zero.mpr hn.ne',
      Nat.zero_le ((denom (n + 1) - 1) ^ 2),
      Nat.le_mul_of_pos_right (denom (n + 1) ^ 2 + 1) hn]

theorem denom_growth (n : ℕ) : n + 1 ≤ denom n := by
  induction n with
  | zero => decide
  | succ n ih => have := denom_double n; omega

theorem digit_pos : ∀ n, 0 < digit n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (denom_pos _) (denom_pos _)

theorem value_pos {a : ℕ → ℕ} (ha : ∀ n, 0 < a n) (n : ℕ) : 0 < value a (n + 1) := by
  induction n with
  | zero => simpa [value] using (one_div_pos.mpr (Nat.cast_pos.mpr (ha 0)) : 0 < 1 / (a 0 : ℝ))
  | succ n ih => exact one_div_pos.mpr (add_pos (Nat.cast_pos.mpr (ha _)) ih)

theorem value_eq (n : ℕ) : value digit (n + 1) = (denom n : ℝ) / denom (n + 1) := by
  induction n with
  | zero => norm_num [value, digit, denom]
  | succ n ih =>
    have h0 : (denom n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (denom_pos _).ne'
    have h1 : (denom (n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (denom_pos _).ne'
    have h2 : (denom (n + 1) : ℝ)^2 + 1 ≠ 0 := by positivity
    rw [value, ih, digit, denom.eq_3 n]
    push_cast
    field_simp

/-- The unsummed tail after a nonempty prefix is a reciprocal product. -/
theorem remainder (n : ℕ) :
    1 - partialSum digit (n + 1) = 1 / ((denom (n + 1) : ℝ) * denom n) := by
  induction n with
  | zero => norm_num [partialSum, value, digit, denom]
  | succ n ih =>
    have h0 : (denom n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (denom_pos _).ne'
    have h1 : (denom (n + 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (denom_pos _).ne'
    have h2 : (denom (n + 1) : ℝ)^2 + 1 ≠ 0 := by positivity
    have h : partialSum digit (n + 2) = partialSum digit (n + 1) + value digit (n + 2) := by
      simp only [partialSum, sum_range_succ]
    rw [h, ← sub_sub, ih, value_eq, denom.eq_3 n]
    push_cast
    field_simp
    ring

theorem denom_to_infinity : Tendsto (fun n => (denom n : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) tendsto_natCast_atTop_atTop
  exact_mod_cast (le_trans (Nat.le_add_right n 1) (denom_growth n))

theorem digit_valid : Valid digit := by
  refine ⟨digit_pos, ?_⟩
  have hproduct : Tendsto (fun n => (denom (n + 1) : ℝ) * denom n) atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) denom_to_infinity
    have h : 1 ≤ (denom (n + 1) : ℝ) := by exact_mod_cast denom_pos (n + 1)
    exact le_mul_of_one_le_left (by positivity) h
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub
    (tendsto_inv_atTop_zero.comp hproduct)
  have hEq (n : ℕ) : partialSum digit (n + 1) =
      1 - ((denom (n + 1) : ℝ) * denom n)⁻¹ := by
    have := remainder n
    rw [one_div] at this
    linarith
  have hlim : Tendsto (fun n => partialSum digit (n + 1)) atTop (𝓝 1) := by
    simpa only [hEq, sub_zero, Function.comp_apply] using h
  exact (tendsto_add_atTop_iff_nat 1).mp hlim

private theorem partial_lt_one {a : ℕ → ℕ} (ha : Valid a) (n : ℕ) : partialSum a n < 1 := by
  have step (k : ℕ) : partialSum a k < partialSum a (k + 1) := by
    simpa only [partialSum, sum_range_succ, lt_add_iff_pos_right] using value_pos ha.1 k
  exact (step n).trans_le
    (le_of_tendsto_of_tendsto' tendsto_const_nhds
      (ha.2.comp (tendsto_add_atTop_nat (n + 1)))
      (fun k => (strictMono_nat_of_lt_succ step).monotone (Nat.le_add_left (n + 1) k)))

private theorem value_eq_of_prefix {a : ℕ → ℕ} (n : ℕ) (ha : ∀ i < n, a i = digit i) :
    value a n = value digit n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [value, value, ha n (by omega), ih (fun i hi => ha i (by omega))]

/-- Any other positive digit stream summing to one is no smaller at its first difference. -/
theorem digit_lex_min {a : ℕ → ℕ} (ha : Valid a) (n : ℕ)
    (hp : ∀ i < n, a i = digit i) : digit n ≤ a n := by
  have hstep : partialSum a (n + 1) = partialSum a n + value a (n + 1) := by
    simp only [partialSum, sum_range_succ]
  have hlt := partial_lt_one ha (n + 1)
  rw [hstep, value, value_eq_of_prefix n hp] at hlt
  have hpart : partialSum a n = partialSum digit n := by
    unfold partialSum
    apply sum_congr rfl
    intro i hi
    exact value_eq_of_prefix (i + 1) (fun j hj => hp j (by have := mem_range.mp hi; omega))
  rw [hpart] at hlt
  cases n with
  | zero =>
    norm_num [partialSum, value, digit] at hlt ⊢
    by_contra hn
    have h : a 0 = 1 := by have := ha.1 0; omega
    simp [h] at hlt
  | succ n =>
    have hr := remainder n
    rw [value_eq] at hlt
    have h0 : 0 < (denom n : ℝ) := by exact_mod_cast denom_pos n
    have h1 : 0 < (denom (n + 1) : ℝ) := by exact_mod_cast denom_pos (n + 1)
    have hdiv : (denom n : ℝ) / denom (n + 1) < 1 := by
      refine (div_lt_one h1).mpr ?_
      have := denom_pos n
      exact_mod_cast (lt_of_lt_of_le (by omega : denom n < 2 * denom n) (denom_double n))
    have hlt' : 1 / ((a (n + 1) : ℝ) + (denom n : ℝ) / denom (n + 1)) <
        1 / ((denom (n + 1) : ℝ) * denom n) := by linarith
    have hden : (denom (n + 1) : ℝ) * denom n <
        (a (n + 1) : ℝ) + (denom n : ℝ) / denom (n + 1) :=
      lt_of_one_div_lt_one_div (by positivity) hlt'
    rw [digit]
    by_contra hn
    have hle : (a (n + 1) : ℝ) + 1 ≤ (denom (n + 1) : ℝ) * denom n := by
      exact_mod_cast (show a (n + 1) + 1 ≤ denom (n + 1) * denom n by omega)
    linarith

theorem digit_step (n : ℕ) : digit (n + 2) = (denom (n + 1) ^ 2 + 1) * digit (n + 1) := by
  rw [digit, digit, denom.eq_3 n]
  ring

theorem digit_dvd_next (n : ℕ) : digit n ∣ digit (n + 1) := by
  cases n with
  | zero => decide
  | succ n =>
    rw [digit_step n]
    exact dvd_mul_left _ _

theorem digit_unique {a : ℕ → ℕ} (ha : Valid a)
    (hmin : ∀ b : ℕ → ℕ, Valid b → ∀ n, (∀ i < n, b i = a i) → a n ≤ b n) :
    a = digit := by
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    exact le_antisymm (hmin _ digit_valid n (fun i hi => (ih i hi).symm))
      (digit_lex_min ha n ih)

end ReversedFractions
