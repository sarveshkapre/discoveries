import TypeClassCounts
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling

/-! The normalized logarithm of the multinomial count for a fixed rational
distribution, taken along integer multiples of its multiplicities. -/
namespace CsirmazAudit

open Filter Topology Real

private theorem log_factorial_residual :
    Tendsto (fun n : ℕ ↦ log n.factorial / (n : ℝ) - log n + 1) atTop (𝓝 0) := by
  have casts : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have log_div_nat : Tendsto (fun n : ℕ ↦ log n / (n : ℝ)) atTop (𝓝 0) := by
    have limit := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp casts
    simpa [Function.comp_def] using limit
  obtain ⟨a, ha, hs⟩ := Stirling.stirlingSeq_has_pos_limit_a
  have log_s : Tendsto (fun n : ℕ ↦ log (Stirling.stirlingSeq n)) atTop (𝓝 (log a)) :=
    (Real.continuousAt_log ha.ne').tendsto.comp hs
  have l₁ := (log_s.add (tendsto_const_nhds (x := log 2 / 2))).div_atTop casts
  have l₂ := log_div_nat.div_const 2
  refine ((l₁.add l₂).congr' ?_).trans ?_
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have formula := Stirling.log_stirlingSeq_formula n
    rw [Real.log_div hn'.ne' (Real.exp_ne_zero _), Real.log_exp,
      Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hn'.ne'] at formula
    field_simp [hn'.ne']
    linarith
  · simp

private theorem log_factorial_scaled (c : ℕ) :
    Tendsto (fun n : ℕ ↦ log (n * c).factorial / (n : ℝ) - (c : ℝ) * log n)
      atTop (𝓝 ((c : ℝ) * log c - c)) := by
  obtain rfl | hc := eq_or_ne c 0
  · simpa using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))
  have hc' : (0 : ℝ) < c := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
  have reindex : Tendsto (fun n : ℕ ↦ n * c) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ by exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hc)) tendsto_id
  have r := (log_factorial_residual.comp reindex).const_mul (c : ℝ)
  have target := r.add (tendsto_const_nhds (x := (c : ℝ) * log c - c))
  rw [mul_zero, zero_add] at target
  refine target.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simp only [Function.comp_def, Nat.cast_mul]
  rw [Real.log_mul hn'.ne' hc'.ne']
  field_simp [hn'.ne', hc'.ne']
  ring

private theorem sum_log_factorial_scaled {A : Type} (s : Finset A) (c : A → ℕ) :
    Tendsto (fun n : ℕ ↦ ∑ a ∈ s, (log (n * c a).factorial / (n : ℝ) - (c a : ℝ) * log n))
      atTop (𝓝 (∑ a ∈ s, ((c a : ℝ) * log (c a) - c a))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s mem ih => simpa only [Finset.sum_insert mem] using (log_factorial_scaled (c a)).add ih

/-- This formulation avoids a varying approximation: take a rational joint law
once, then use lengths which are multiples of its common denominator. -/
theorem multinomial_log_rate {A : Type} [Fintype A] (c : A → ℕ) (denom : ℕ)
    (total : ∑ a, c a = denom) (count : ℕ → ℕ)
    (formula : ∀ n, count n * (∏ a, (n * c a).factorial) = (n * denom).factorial) :
    Tendsto (fun n : ℕ ↦ log (count n) / (n : ℝ)) atTop
      (𝓝 ((denom : ℝ) * log denom - ∑ a, (c a : ℝ) * log (c a))) := by
  have s := sum_log_factorial_scaled Finset.univ c
  have r := (log_factorial_scaled denom).sub s
  have tc : ∑ a, (c a : ℝ) = denom := by exact_mod_cast total
  have lim : (denom : ℝ) * log denom - denom -
      ∑ i, ((c i : ℝ) * log (c i) - c i) =
      (denom : ℝ) * log denom - ∑ a, (c a : ℝ) * log (c a) := by
    rw [Finset.sum_sub_distrib, tc]
    ring
  rw [lim] at r
  refine r.congr' (Eventually.of_forall fun n ↦ ?_)
  have pos : 0 < count n := by
    have nz : count n * (∏ a, (n * c a).factorial) ≠ 0 := formula n ▸ (Nat.factorial_ne_zero _)
    exact Nat.pos_of_ne_zero (fun h ↦ nz (by rw [h, zero_mul]))
  have ln := congrArg (fun x : ℕ ↦ log (x : ℝ)) (formula n)
  simp only [Nat.cast_mul, Nat.cast_prod] at ln
  rw [Real.log_mul (by positivity) (by positivity), Real.log_prod (fun _ _ ↦ by positivity)] at ln
  simp only [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_mul, tc]
  rw [← ln]
  ring

def repeatedWord {A : Type} {denom : ℕ} (word : Fin denom → A) (n : ℕ) :
    Fin (n * denom) → A := word ∘ Prod.snd ∘ finProdFinEquiv.symm

private def repeatedFibreEquiv {A : Type} {denom : ℕ} (word : Fin denom → A) (n : ℕ) (a : A) :
    {i // repeatedWord word n i = a} ≃ Fin n × {i // word i = a} where
  toFun i := ⟨(finProdFinEquiv.symm i.val).1, (finProdFinEquiv.symm i.val).2, i.property⟩
  invFun ij := ⟨finProdFinEquiv (ij.1, ij.2.val), by
    change word (finProdFinEquiv.symm (finProdFinEquiv (ij.1, ij.2.val))).2 = a
    rw [Equiv.symm_apply_apply]
    exact ij.2.property⟩
  left_inv i := by
    apply Subtype.ext
    exact finProdFinEquiv.apply_symm_apply i.val
  right_inv ij := by
    rcases ij with ⟨i,j⟩
    apply Prod.ext
    · change (finProdFinEquiv.symm (finProdFinEquiv (i,j.val))).1 = i
      rw [Equiv.symm_apply_apply]
    · apply Subtype.ext
      change (finProdFinEquiv.symm (finProdFinEquiv (i,j.val))).2 = j.val
      rw [Equiv.symm_apply_apply]

/-- Entropy of the empirical distribution, measured with the natural logarithm. -/
noncomputable def empiricalEntropy {A : Type} [Fintype A] [DecidableEq A] {denom : ℕ}
    (word : Fin denom → A) : ℝ :=
  (denom * log denom - ∑ a : A, let c := Fintype.card {i // word i = a}; c * log c) / denom

theorem repeated_typeclass_rate {A : Type} [Fintype A] [DecidableEq A] {denom : ℕ}
    (word : Fin denom → A) :
    Tendsto (fun n : ℕ ↦ log (Fintype.card (TypeClass (repeatedWord word n))) /
      ((n : ℝ) * denom)) atTop (𝓝 (empiricalEntropy word)) := by
  classical
  let c (a : A) := Fintype.card {i // word i = a}
  have total : ∑ a, c a = denom := by
    rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv word), Fintype.card_fin]
  have repeated (n : ℕ) (a : A) : Fintype.card {i // repeatedWord word n i = a} = n * c a := by
    rw [Fintype.card_congr (repeatedFibreEquiv word n a), Fintype.card_prod, Fintype.card_fin]
  have formula n : _ := typeclass_multinomial_product (repeatedWord word n)
  simp only [repeated] at formula
  have rate := (multinomial_log_rate c denom total _ formula).div_const (denom : ℝ)
  simpa only [empiricalEntropy, div_div] using rate

#print axioms multinomial_log_rate
#print axioms repeated_typeclass_rate
end CsirmazAudit
