import Matrices
namespace InitialPermutable.Swap
open Filter Topology Real
open scoped Matrix.Norms.Operator NNReal
noncomputable section

def complexB (h : ℕ) : Matrix (State h) (State h) ℂ :=
  (Nat.castRingHom ℂ).mapMatrix (B h)

theorem compare_norm (h n : ℕ) :
    ‖complexB h ^ n‖ ≤ (W h n : ℝ) ∧ (W h n : ℝ) ≤ (2:ℝ)^h * ‖complexB h ^ n‖ := by
  have hw : (W h n : ℝ) =
      ∑ i, ∑ j, ‖(complexB h ^ n) i j‖ := by
    rw [W_power,complexB,← map_pow, RingHom.mapMatrix_apply]
    simp [Matrix.map_apply]
  rw [hw,Matrix.linfty_opNorm_def]
  constructor
  · simp_rw [← coe_nnnorm]
    simp_rw [← NNReal.coe_sum]
    apply NNReal.coe_le_coe.mpr
    apply Finset.sup_le
    intro i hi
    exact Finset.single_le_sum (f := fun i => ∑ j, ‖(complexB h ^ n) i j‖₊)
      (fun _ _ => zero_le) hi
  · let m := Finset.univ.sup fun i => ∑ j, ‖(complexB h ^ n) i j‖₊
    have he : (2:ℝ)^h * (m:ℝ) = ∑ _i : State h, (m:ℝ) := by simp [state_size]
    rw [he]
    apply Finset.sum_le_sum
    intro i hi
    simp_rw [← coe_nnnorm, ← NNReal.coe_sum]
    exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun i => ∑ j, ‖(complexB h ^ n) i j‖₊) hi)

theorem op_lim (h : ℕ) :
    Tendsto (fun n : ℕ => log ‖complexB h ^ n‖ / n) atTop (𝓝 (pressure h)) := by
  have ht := (mass_lim h).sub ((tendsto_const_nhds (x := log ((2:ℝ)^h))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [sub_zero] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le ht (mass_lim h)
  · intro n
    obtain ⟨_,hu⟩ := compare_norm h n
    have hp := (wpos h n).trans_le hu
    have hq : 0 < ‖complexB h ^ n‖ := pos_of_mul_pos_right hp (by positivity)
    have hl := Real.log_le_log (wpos h n) hu
    rw [log_mul (by positivity) hq.ne'] at hl
    change log (W h n) / (n:ℝ) - log ((2:ℝ)^h) / n ≤ _
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · intro n
    obtain ⟨hl,hu⟩ := compare_norm h n
    have hq := pos_of_mul_pos_right ((wpos h n).trans_le hu) (by positivity)
    exact div_le_div_of_nonneg_right (log_le_log hq hl) (by positivity)

theorem radius_eq (h : ℕ) :
    (spectralRadius ℂ (complexB h)).toReal = exp (pressure h) := by
  have ht : Tendsto (fun n : ℕ => ‖complexB h ^ n‖ ^ (1/(n:ℝ))) atTop
      (𝓝 (exp (pressure h))) := by
    apply (Real.continuous_exp.continuousAt.tendsto.comp (op_lim h)).congr'
    apply Eventually.of_forall
    intro n
    have hp := pos_of_mul_pos_right ((wpos h n).trans_le (compare_norm h n).2) (by positivity)
    simp only [Real.rpow_def_of_pos hp,Function.comp_apply,mul_one_div]
  rw [tendsto_nhds_unique (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (complexB h))
    (ENNReal.tendsto_ofReal ht), ENNReal.toReal_ofReal (exp_pos _).le]

theorem spectral_bounds (h : ℕ) (hh : 1 ≤ h) :
    let ρ := (spectralRadius ℂ (complexB h)).toReal
    ρ ^ (1 / (2:ℝ)^h) ≤ growth ∧ growth ≤ ρ ^ (1 / ((2:ℝ)^h-1)) := by
  simp only [radius_eq]
  exact roots_bounds h hh
#print axioms spectral_bounds
end
end InitialPermutable.Swap
