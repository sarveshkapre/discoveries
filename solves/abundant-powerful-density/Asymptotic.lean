import Powerful
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Topology

namespace A363170

noncomputable def baseWeight (b : ℕ) : ℝ :=
  if Squarefree b then 1 / Real.sqrt ((b : ℝ) ^ 3) else 0

noncomputable def countTerm (X b : ℕ) : ℝ :=
  if Squarefree b then (Nat.sqrt (X / b ^ 3) : ℝ) / Real.sqrt (X : ℝ) else 0

private theorem sqrt_cube (b : ℕ) :
    Real.sqrt ((b : ℝ) ^ 3) = (b : ℝ) ^ (3 / 2 : ℝ) := by
  rw [Real.sqrt_eq_rpow]
  rw [show (3 / 2 : ℝ) = (3 : ℕ) * (1 / 2 : ℝ) by norm_num,
    Real.rpow_natCast_mul (by positivity)]

theorem baseWeight_summable : Summable baseWeight := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1 : ℝ) < 3 / 2)).of_nonneg_of_le
    (fun b => by unfold baseWeight; split <;> positivity) ?_
  intro b
  unfold baseWeight
  rw [sqrt_cube]
  split
  · exact le_rfl
  · positivity

private theorem sqrt_div_bounds (X d : ℕ) (hd : 0 < d) :
    (Nat.sqrt (X / d) : ℝ) ≤ Real.sqrt ((X : ℝ) / d) ∧
      Real.sqrt ((X : ℝ) / d) < (Nat.sqrt (X / d) : ℝ) + 1 := by
  have h₁ : (Nat.sqrt (X / d)) ^ 2 * d ≤ X :=
    (Nat.le_div_iff_mul_le hd).mp (Nat.sqrt_le' _)
  have h₂ : X < (Nat.sqrt (X / d) + 1) ^ 2 * d := by
    by_contra! hx
    have hh := (Nat.le_div_iff_mul_le hd).mpr hx
    exact (Nat.not_succ_le_self _) (Nat.le_sqrt'.mpr hh)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have h₁' : (Nat.sqrt (X / d) : ℝ) ^ 2 ≤ (X : ℝ) / d :=
    (le_div_iff₀ hd').mpr (by exact_mod_cast h₁)
  have h₂' : (X : ℝ) / d < ((Nat.sqrt (X / d) : ℝ) + 1) ^ 2 :=
    (div_lt_iff₀ hd').mpr (by exact_mod_cast h₂)
  have hl := Real.sqrt_le_sqrt h₁'
  have hu := (Real.sqrt_lt_sqrt_iff (by positivity : 0 ≤ (X : ℝ) / d)).mpr h₂'
  rw [Real.sqrt_sq (by positivity)] at hl
  rw [Real.sqrt_sq (by positivity)] at hu
  exact ⟨hl, hu⟩

theorem countTerm_bounds (X b : ℕ) (hX : 0 < X) :
    baseWeight b - (Real.sqrt (X : ℝ))⁻¹ ≤ countTerm X b ∧
      countTerm X b ≤ baseWeight b := by
  by_cases hb : Squarefree b
  · simp only [baseWeight, countTerm, if_pos hb]
    have hbpos : 0 < b := Nat.pos_of_ne_zero hb.ne_zero
    have hS : 0 < Real.sqrt (X : ℝ) := by positivity
    obtain ⟨hl, hu⟩ := sqrt_div_bounds X (b ^ 3) (pow_pos hbpos 3)
    rw [Nat.cast_pow, Real.sqrt_div (by positivity : 0 ≤ (X : ℝ))] at hl hu
    refine ⟨?_, ?_⟩
    · apply (le_div_iff₀ hS).mpr
      rw [sub_mul, inv_mul_cancel₀ hS.ne', div_mul_eq_mul_div, one_mul]
      linarith
    · apply (div_le_iff₀ hS).mpr
      rwa [div_mul_eq_mul_div, one_mul]
  · simp only [countTerm, baseWeight, if_neg hb, zero_sub, neg_nonpos]
    exact ⟨by positivity, le_rfl⟩

theorem countTerm_tendsto (b : ℕ) :
    Tendsto (fun X : ℕ => countTerm X b) atTop (𝓝 (baseWeight b)) := by
  have hs : Tendsto (fun X : ℕ => Real.sqrt (X : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hi := tendsto_inv_atTop_zero.comp hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun X : ℕ => baseWeight b - (Real.sqrt (X : ℝ))⁻¹)
    ?_ tendsto_const_nhds ?_ ?_
  · simpa only [sub_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := baseWeight b)).sub hi
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
    exact (countTerm_bounds X b hX).1
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
    exact (countTerm_bounds X b hX).2

private theorem countTerm_eq_zero_of_lt (X b : ℕ) (hb : X < b) : countTerm X b = 0 := by
  unfold countTerm
  split
  · have hpow := hb.trans_le (Nat.le_self_pow (by decide : 3 ≠ 0) b)
    rw [Nat.div_eq_of_lt hpow]
    norm_num
  · rfl

theorem powerfulCount_tendsto :
    Tendsto (fun X : ℕ => (powerfulCount X : ℝ) / Real.sqrt (X : ℝ))
      atTop (𝓝 (∑' b, baseWeight b)) := by
  classical
  have hbound : ∀ᶠ X : ℕ in atTop, ∀ b, ‖countTerm X b‖ ≤ baseWeight b := by
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX b
    rw [Real.norm_of_nonneg (by unfold countTerm; split <;> positivity)]
    exact (countTerm_bounds X b hX).2
  have ht := tendsto_tsum_of_dominated_convergence baseWeight_summable countTerm_tendsto hbound
  have heq (X : ℕ) :
      (∑' b, countTerm X b) = (powerfulCount X : ℝ) / Real.sqrt (X : ℝ) := by
    rw [tsum_eq_sum (s := (Finset.Icc 1 X).filter Squarefree)]
    · rw [powerfulCount_eq_sum, Nat.cast_sum, div_eq_mul_inv, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b hb
      simp [countTerm, (Finset.mem_filter.mp hb).2, div_eq_mul_inv]
    · intro b hb
      by_cases hs : Squarefree b
      · have hbpos : 1 ≤ b := Nat.pos_of_ne_zero hs.ne_zero
        exact countTerm_eq_zero_of_lt X b (by simpa [Finset.mem_filter, Finset.mem_Icc, hbpos, hs] using hb)
      · simp [countTerm, hs]
  simpa only [heq] using ht


theorem one_le_baseWeight_tsum : 1 ≤ ∑' b, baseWeight b := by
  have h := baseWeight_summable.le_tsum (i := 1) (fun b _ => by
    unfold baseWeight
    split <;> positivity)
  simpa [baseWeight] using h

/-- The limiting probability of a particular squarefree cubic factor. -/
theorem squarefree_factor_tendsto (b : ℕ) :
    Tendsto (fun X : ℕ =>
      (if Squarefree b then (Nat.sqrt (X / b ^ 3) : ℝ) else 0) / (powerfulCount X : ℝ))
      atTop (𝓝 (baseWeight b / (∑' c, baseWeight c))) := by
  have hpositive : 0 < ∑' c, baseWeight c := lt_of_lt_of_le zero_lt_one one_le_baseWeight_tsum
  refine ((countTerm_tendsto b).div powerfulCount_tendsto hpositive.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with X hX
  have hs : Real.sqrt (X : ℝ) ≠ 0 := by positivity
  simp only [countTerm]
  split <;> simp [div_div_div_cancel_right₀, hs]

end A363170

#print axioms A363170.powerfulCount_tendsto

#print axioms A363170.squarefree_factor_tendsto
