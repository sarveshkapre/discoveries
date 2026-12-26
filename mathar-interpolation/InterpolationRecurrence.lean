module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Tactic

@[expose] public section

namespace InterpolationRecurrence

open Polynomial

/-- The nodes and data in the accepted A394578 statement. -/
noncomputable def interpolant (n : ℕ) : Polynomial ℝ :=
  Lagrange.interpolate (Finset.range (n + 1)) (fun i : ℕ => (i : ℝ) + 1)
    (fun i : ℕ => if i = 0 then (0 : ℝ) else 1)

/-- Kimberling's original sequence, including its zero at index zero. -/
noncomputable def term (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * (n : ℤ) - 1) * (interpolant n).eval ((n : ℝ) + 1 / 2)

private noncomputable def factor (i : ℕ) : Polynomial ℝ :=
  C (((i : ℝ) + 1)⁻¹) * (C ((i : ℝ) + 2) - Polynomial.X)

private theorem interpolant_eq_product (n : ℕ) :
    interpolant n = 1 - ∏ i ∈ Finset.range n, factor i := by
  symm
  unfold interpolant
  apply Lagrange.eq_interpolate_of_eval_eq _ (fun i j _ _ h => by exact_mod_cast add_right_cancel h)
  · have hP : (∏ i ∈ Finset.range n, factor i).natDegree ≤ n := by
      apply (natDegree_prod_le _ _).trans
      calc
        _ ≤ ∑ _ ∈ Finset.range n, 1 := Finset.sum_le_sum (fun i _ => by
          apply (natDegree_C_mul_le _ _).trans
          exact (natDegree_sub_le _ _).trans (by simp))
        _ = n := by simp
    have h : (1 - ∏ i ∈ Finset.range n, factor i).natDegree ≤ n := by
      exact (natDegree_sub_le _ _).trans (max_le (by simp) hP)
    apply (Polynomial.degree_le_of_natDegree_le h).trans_lt
    rw [Finset.card_range]
    exact WithBot.coe_lt_coe.mpr (Nat.lt_succ_self n)
  · intro i hi
    rw [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_prod]
    by_cases h : i = 0
    · subst i
      simp only [Nat.cast_zero, zero_add]
      have hp : (∏ i ∈ Finset.range n, (factor i).eval 1) = 1 := by
        apply Finset.prod_eq_one
        intro i _
        simp only [factor, eval_mul, eval_C, eval_sub, eval_X]
        have hnonzero : (i : ℝ) + 1 ≠ 0 := by positivity
        field_simp
        ring
      rw [hp, sub_self, if_true]
    · rw [if_neg h]
      have hj : i - 1 ∈ Finset.range n :=
        Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
      have hp : (∏ k ∈ Finset.range n, (factor k).eval ((i : ℝ) + 1)) = 0 := by
        apply Finset.prod_eq_zero hj
        simp only [factor, eval_mul, eval_C, eval_sub, eval_X]
        rw [Nat.cast_sub (by omega : 1 ≤ i)]
        push_cast
        ring
      rw [hp, sub_zero]

private noncomputable def normalizedCorrection (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 / 2 - (i : ℝ)) / ((i : ℝ) + 1)

private theorem evaluate_interpolant (n : ℕ) :
    (interpolant n).eval ((n : ℝ) + 1 / 2) = 1 - normalizedCorrection n := by
  rw [interpolant_eq_product, eval_sub, eval_one, eval_prod]
  congr 1
  unfold normalizedCorrection
  have h0 : ∀ i, (factor i).eval ((n : ℝ) + 1 / 2) =
      ((i : ℝ) + 3 / 2 - (n : ℝ)) / ((i : ℝ) + 1) := by
    intro i
    simp only [factor, eval_sub, eval_X, eval_C, eval_mul, div_eq_mul_inv]
    ring
  simp_rw [h0]
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
  congr 1
  calc
    _ = ∏ i ∈ Finset.range n, (1 / 2 - ((n - 1 - i : ℕ) : ℝ)) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hlt := Finset.mem_range.mp hi
      rw [Nat.cast_sub (by omega : i ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
      push_cast
      ring
    _ = _ := Finset.prod_range_reflect (fun i : ℕ => (1 / 2 : ℝ) - (i : ℝ)) n

private noncomputable def geometricTerm (n : ℕ) : ℝ := 4 ^ n / 2
private noncomputable def correction (n : ℕ) : ℝ := geometricTerm n * normalizedCorrection n

private theorem term_eq (n : ℕ) : term n = geometricTerm n - correction n := by
  unfold term correction geometricTerm
  rw [evaluate_interpolant, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_mul,
    zpow_two, zpow_natCast, zpow_one]
  norm_num
  ring

private theorem geometric_step (n : ℕ) : geometricTerm (n + 1) = 4 * geometricTerm n := by
  simp only [geometricTerm, pow_succ]
  ring

private theorem correction_step (n : ℕ) :
    ((n : ℝ) + 1) * correction (n + 1) = (2 - 4 * (n : ℝ)) * correction n := by
  unfold correction
  rw [geometric_step, show normalizedCorrection (n + 1) =
      normalizedCorrection n * ((1 / 2 - (n : ℝ)) / ((n : ℝ) + 1)) from Finset.prod_range_succ _ _]
  have hnonzero : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- Mathar's recurrence at exactly the indices where all four terms occur. -/
theorem mathar_recurrence (n : ℕ) (hn : 3 ≤ n) :
    (n : ℝ) * term n + 2 * (-2 * (n : ℝ) + 1) * term (n - 1) +
      16 * (-(n : ℝ) + 3) * term (n - 2) + 32 * (2 * (n : ℝ) - 7) * term (n - 3) = 0 := by
  let m := n - 3
  have h0 : n = m + 3 := by omega
  have h1 : n - 1 = m + 2 := by omega
  have h2 : n - 2 = m + 1 := by omega
  simp only [term_eq]
  rw [h1, h2, show n - 3 = m from rfl, h0]
  rw [show m + 3 = (m + 2) + 1 from rfl, geometric_step (m + 2),
    show m + 2 = (m + 1) + 1 from rfl, geometric_step (m + 1), geometric_step m]
  have c3 := correction_step (m + 2)
  have c2 := correction_step (m + 1)
  have c1 := correction_step m
  push_cast at *
  linear_combination -c3 + 8 * c2 - 16 * c1

private theorem catalan_step (n : ℕ) :
    ((n : ℝ) + 2) * (catalan (n + 1) : ℝ) = (4 * (n : ℝ) + 2) * (catalan n : ℝ) := by
  have hc := Nat.succ_mul_centralBinom_succ n
  rw [← succ_mul_catalan_eq_centralBinom (n + 1), ← succ_mul_catalan_eq_centralBinom n] at hc
  have hh := congrArg (fun n : ℕ => (n : ℝ)) hc
  push_cast at hh
  apply mul_left_cancel₀ (show (n : ℝ) + 1 ≠ 0 by positivity)
  linear_combination hh

private theorem correction_eq_catalan (n : ℕ) :
    correction (n + 1) = (-1 : ℝ) ^ n * (catalan n : ℝ) := by
  induction n with
  | zero => norm_num [correction, geometricTerm, normalizedCorrection, Finset.prod_range_one]
  | succ n ih =>
    have h := correction_step (n + 1)
    rw [ih] at h
    push_cast at h
    apply mul_left_cancel₀ (show (n : ℝ) + 2 ≠ 0 by positivity)
    rw [pow_succ]
    linear_combination h + (-1 : ℝ) ^ n * catalan_step n

theorem term_zero : term 0 = 0 := by
  rw [term_eq]
  simp [correction, geometricTerm, normalizedCorrection]

/-- The correction to the geometric term is a signed Catalan number. -/
theorem term_succ_eq (n : ℕ) :
    term (n + 1) = 2 * 4 ^ n - (-1 : ℝ) ^ n * (catalan n : ℝ) := by
  rw [term_eq, correction_eq_catalan]
  unfold geometricTerm
  rw [pow_succ]
  ring

private theorem normalizedCorrection_step (n : ℕ) :
    normalizedCorrection (n + 1) =
      normalizedCorrection n * ((1 / 2 - (n : ℝ)) / ((n : ℝ) + 1)) :=
  Finset.prod_range_succ _ _

private theorem normalizedCorrection_bound (n : ℕ) :
    |normalizedCorrection (n + 1)| ≤ 1 / (2 * ((n : ℝ) + 1)) := by
  induction n with
  | zero => norm_num [normalizedCorrection, Finset.prod_range_one]
  | succ n ih =>
    have h : |(1 / 2 - ((n + 1 : ℕ) : ℝ)) / (((n + 1 : ℕ) : ℝ) + 1)| ≤
        ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
      push_cast
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1 + 1),
        show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
      apply (div_le_div_iff_of_pos_right (by positivity)).mpr
      rw [abs_le]
      exact ⟨by linarith, by linarith [Nat.cast_nonneg (α := ℝ) n]⟩
    rw [normalizedCorrection_step, abs_mul]
    calc
      _ ≤ (1 / (2 * ((n : ℝ) + 1))) * (((n : ℝ) + 1) / ((n : ℝ) + 2)) :=
        mul_le_mul ih h (abs_nonneg _) (by positivity)
      _ = _ := by
        push_cast
        field_simp
        ring

open Filter Topology in
/-- The actual consecutive-term ratio has limit four. -/
theorem ratio_tendsto_four : Tendsto (fun n : ℕ => term (n + 1) / term n) atTop (𝓝 4) := by
  have hindex : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hbound : Tendsto (fun n : ℕ => 1 / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have hinv := tendsto_inv_atTop_zero.comp hindex
    simpa only [Function.comp_apply, one_div, mul_inv_rev, zero_mul] using
      hinv.mul_const (2⁻¹ : ℝ)
  have hshift : Tendsto (fun n : ℕ => normalizedCorrection (n + 1)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => by simpa only [Real.norm_eq_abs] using normalizedCorrection_bound n) hbound
  have hbase : Tendsto normalizedCorrection atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hshift
  have hnum : Tendsto (fun n : ℕ => 4 * (1 - normalizedCorrection (n + 1))) atTop (𝓝 4) := by
    simpa using (tendsto_const_nhds (x := (4 : ℝ))).mul (tendsto_const_nhds (x := (1 : ℝ)).sub hshift)
  have hden : Tendsto (fun n : ℕ => 1 - normalizedCorrection n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds (x := (1 : ℝ)).sub hbase
  have ht := hnum.div hden (one_ne_zero : (1 : ℝ) ≠ 0)
  simp only [div_one] at ht
  apply ht.congr
  intro n
  rw [term_eq, term_eq, correction, correction, geometric_step]
  have hg : geometricTerm n ≠ 0 := by unfold geometricTerm; positivity
  rw [show 4 * geometricTerm n - 4 * geometricTerm n * normalizedCorrection (n + 1) =
      geometricTerm n * (4 * (1 - normalizedCorrection (n + 1))) by ring,
    ← mul_one_sub, mul_div_mul_left _ _ hg]
  rfl

#print axioms mathar_recurrence
#print axioms term_succ_eq
#print axioms ratio_tendsto_four

end InterpolationRecurrence
