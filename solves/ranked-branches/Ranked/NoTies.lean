import Ranked.SizeBias

/-!
# The pieces have distinct lengths

Conditional on the tail vector w, a tie between the first piece and
its j-th successor requires a uniform draw to equal wⱼ/(1+wⱼ).
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Ranked

theorem avoid (a : ℝ) : ∀ᵐ u ∂uniform, u ≠ a := by
  apply ae_restrict_of_ae
  simp [ae_iff, measure_singleton]

theorem prepend_ae {p : Row → Prop} (mp : MeasurableSet {w | p w})
    (h : ∀ᵐ w ∂gem, ∀ᵐ u ∂uniform, p (prepend u w)) : ∀ᵐ w ∂gem, p w := by
  have m : MeasurableSet {z : ℝ × Row | p (prepend z.1 z.2)} :=
    (prepend_meas measurable_fst measurable_snd) mp
  rw [← prepend_law.map_eq, ae_map_iff prepend_law.aemeasurable mp, Measure.ae_prod_iff_ae_ae m]
  exact (Measure.ae_ae_comm (p := fun u w => p (prepend u w)) m).mpr h

theorem unequal (i j : ℕ) (h : i < j) : ∀ᵐ w ∂gem, w i ≠ w j := by
  induction i generalizing j with
  | zero =>
    obtain _|j := j
    · omega
    refine prepend_ae ?_ ?_
    · exact (measurableSet_eq_fun (f := fun w : Row => w 0) (g := fun w => w (j+1))
        (measurable_pi_apply 0) (measurable_pi_apply (j+1))).compl
    filter_upwards [gem_valid] with w hw
    filter_upwards [avoid (contract (w j))] with u a
    intro e
    change u = (1-u)*w j at e
    apply a
    refine (eq_div_iff (ne_of_gt (add_pos zero_lt_one (hw.1 j)))).mpr ?_
    linarith
  | succ i ih =>
    obtain _|j := j
    · omega
    refine prepend_ae ?_ ?_
    · exact (measurableSet_eq_fun (f := fun w : Row => w (i+1)) (g := fun w => w (j+1))
        (measurable_pi_apply (i+1)) (measurable_pi_apply (j+1))).compl
    filter_upwards [ih j (Nat.lt_of_succ_lt_succ h)] with w hw
    filter_upwards [unit_support] with u hu
    intro e
    exact hw (mul_left_cancel₀ (sub_pos.mpr hu.2).ne' e)

theorem gem_distinct : ∀ᵐ w ∂gem, Function.Injective w := by
  have p : ∀ᵐ w ∂gem, ∀ i j : ℕ, i < j → w i ≠ w j := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases h : i < j
    · exact (unequal i j h).mono fun _ e _ => e
    · exact ae_of_all _ fun _ a => (h a).elim
  filter_upwards [p] with w h
  intro i j e
  exact le_antisymm (le_of_not_gt fun t => h _ _ t e.symm) (le_of_not_gt fun t => h _ _ t e)

end Ranked
