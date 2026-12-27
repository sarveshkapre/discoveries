import Ranked.Residual

/-!
# Exchange the first two pieces

If the first two lengths are u and v(1-u), then weighting by 1-u
turns their joint law into area measure on a triangle. This elementary
symmetry is the only change of variables used in the deletion proof.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Ranked

theorem cut_integral (f : ℝ → ℝ) {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) :
    (∫ v, c * f (c*v) ∂uniform) = ∫ v, (Iic c).indicator f v ∂uniform := by
  rw [unit_integral, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left f hc.1.ne', smul_eq_mul, mul_inv_cancel_left₀ hc.1.ne',
    mul_zero, mul_one, unit_integral, intervalIntegral.integral_of_le hc.1.le,
    intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator measurableSet_Iic,
    Ioc_inter_Iic, inf_eq_right.mpr hc.2.le]

private theorem into_triangle (F : ℝ → ℝ → ℝ) :
    (∫ u, ∫ v, (1-u)*F u ((1-u)*v) ∂uniform ∂uniform) =
    ∫ u, ∫ v, (Iic (1-u)).indicator (F u) v ∂uniform ∂uniform := by
  apply integral_congr_ae
  filter_upwards [unit_support] with u h
  exact cut_integral (F u) ⟨sub_pos.mpr h.2,sub_lt_self _ h.1⟩

theorem triangle {F : ℝ → ℝ → ℝ} (m : Measurable (Function.uncurry F))
    {C : ℝ} (h : ∀ u v, F u v ∈ Icc (0:ℝ) C) :
    (∫ u, ∫ v, (1-u)*F u ((1-u)*v) ∂uniform ∂uniform) =
    ∫ u, ∫ v, (1-u)*F ((1-u)*v) u ∂uniform ∂uniform := by
  have int : Integrable
      (Function.uncurry fun u : ℝ => (Iic (1-u)).indicator (F u)) (uniform.prod uniform) := by
    let S := {p : ℝ × ℝ | p.2 ≤ 1-p.1}
    have ms : MeasurableSet S := measurableSet_le measurable_snd (measurable_const.sub measurable_fst)
    exact (bounded m C (ae_of_all _ fun p => h p.1 p.2)).indicator ms
  rw [into_triangle, into_triangle (fun u v => F v u), integral_integral_swap int]
  refine integral_congr_ae (ae_of_all _ fun u => integral_congr_ae (ae_of_all _ fun v => ?_))
  simp only [indicator, mem_Iic, show u ≤ 1-v ↔ v ≤ 1-u by constructor <;> intro <;> linarith]

theorem inner_meas {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (ν : Measure Y) [SFinite ν] {f : X → Y → ℝ}
    (m : Measurable (Function.uncurry f)) : Measurable fun x => ∫ y, f x y ∂ν :=
  m.stronglyMeasurable.integral_prod_right.measurable

theorem peel {f : Row → ℝ} (m : Measurable f) (h : Integrable f gem) :
    (∫ w, f w ∂gem) = ∫ u, ∫ w, f (prepend u w) ∂gem ∂uniform := by
  rw [← prepend_law.integral_comp m.aestronglyMeasurable, integral_prod]
  · rfl
  · exact (prepend_law.measurePreserving
      (prepend_meas measurable_fst measurable_snd)).integrable_comp_of_integrable h

end Ranked
