import Ranked.Band

/-!
# Two descriptions of a selected mass

We first compare finite measures on all measurable sets. This lets us
apply the result to an unbounded integrable derivative, without ever
claiming that derivative is bounded at zero.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Ranked

def bias (i : ℕ) : Measure ℝ :=
  (pd.withDensity (fun w => ENNReal.ofReal (w i))).map (fun w => w i)

def slice (i : ℕ) : Measure ℝ :=
  ((uniform.prod pd).restrict (band i)).map Prod.fst

instance bias_finite (i : ℕ) : IsFiniteMeasure (bias i) := by
  have b : Integrable (fun w : Row => w i) pd :=
    bounded (measurable_pi_apply i) 1 (pd_valid.mono fun _ hw => hw.mem i)
  have := isFiniteMeasure_withDensity_ofReal b.2
  unfold bias
  infer_instance

instance slice_finite (i : ℕ) : IsFiniteMeasure (slice i) := by
  unfold slice
  infer_instance

theorem bias_integral (i : ℕ) {g : ℝ → ℝ} (m : Measurable g) :
    (∫ x, g x ∂bias i) = ∫ w, w i*g (w i) ∂pd := by
  rw [bias, integral_map_of_stronglyMeasurable (measurable_pi_apply i) m.stronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (measurable_pi_apply i).ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [pd_valid] with w h
  rw [ENNReal.toReal_ofReal (h.mem i).1, smul_eq_mul]

theorem slice_integral (i : ℕ) {g : ℝ → ℝ} (m : Measurable g) :
    (∫ x, g x ∂slice i) = ∫ p, (band i).indicator (fun q => g q.1) p ∂uniform.prod pd := by
  rw [slice, integral_map_of_stronglyMeasurable measurable_fst m.stronglyMeasurable,
    integral_indicator (band_meas i)]

def ask (i : ℕ) (g : ℝ → ℝ) := (slot i).indicator (fun p => g p.1)

theorem ask_probe (i : ℕ) {S : Set ℝ} (m : MeasurableSet S) :
    Probe (ask i (S.indicator 1)) 1 := by
  constructor
  · exact ((measurable_one.indicator m).comp measurable_fst).indicator (slot_meas i)
  · intro p
    unfold ask
    simp only [indicator, Pi.one_apply]
    split_ifs <;> norm_num

theorem Regular.ask_sum {w : Row} (r : Regular w) (i : ℕ) (g : ℝ → ℝ) :
    (∑' j, w j * ask i g (mark j w)) = sorted w i*g (sorted w i) := by
  rw [tsum_eq_single (r.orderEquiv i), ask, r.perm]
  · rw [indicator_of_mem ((r.in_slot _ _).mpr (r.pos_order i))]
    rfl
  · intro j e
    have a : mark j w ∉ slot i := fun h => e (r.pos_inj
      (((r.in_slot _ _).mp h).trans (r.pos_order i).symm))
    rw [ask, indicator_of_notMem a, mul_zero]

theorem slice_as_cuts (i : ℕ) {g : ℝ → ℝ} (m : Measurable g) (h : Integrable g uniform) :
    (∫ x, g x ∂slice i) = ∫ u, ∫ w, ask i g (u,scaled (1-u) w) ∂gem ∂uniform := by
  rw [slice_integral i m, integral_prod _ ((h.comp_fst pd).indicator (band_meas i))]
  apply integral_congr_ae
  filter_upwards [unit_support] with u hu
  have a : Measurable fun w => (band i).indicator (fun q => g q.1) (u,w) :=
    ((m.comp measurable_fst).indicator (band_meas i)).comp (measurable_const.prodMk measurable_id)
  rw [← sorted_law.integral_comp a.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [gem_regular] with w r
  simp only [Function.comp_apply, ask, indicator]
  classical
  exact if_congr (r.slot_band hu i).symm rfl rfl

theorem bias_eq_slice (i : ℕ) : bias i = slice i := by
  ext S m
  have mg : Measurable (S.indicator (1 : ℝ → ℝ)) := measurable_one.indicator m
  have h := (ask_probe i m).size_biased
  apply ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _) |>.mp
  rw [← measureReal_def, ← measureReal_def, ← integral_indicator_one m, ← integral_indicator_one m,
    bias_integral i mg, slice_as_cuts i mg ((integrable_const 1).indicator m)]
  refine Eq.trans ?_ h
  rw [← sorted_law.integral_comp (f := fun w => w i*S.indicator 1 (w i))
    ((measurable_pi_apply i).mul (mg.comp (measurable_pi_apply i))).aestronglyMeasurable]
  exact integral_congr_ae (gem_regular.mono fun _ r => (r.ask_sum i _).symm)

theorem pd_deletion : Deletion pd := by
  refine ⟨pd_valid.mono fun _ h i => ⟨h.1 i,h.le_one i⟩,pd_anti,?_⟩
  intro i g m h
  have a : Integrable g uniform :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h
  rw [← bias_integral i m, bias_eq_slice, slice_integral i m,
    integral_prod_symm _ ((a.comp_fst pd).indicator (band_meas i))]
  apply integral_congr_ae
  filter_upwards [pd_valid, pd_anti] with w hw ha
  obtain ⟨l,e,b⟩ := limits hw ha i
  have eq : (fun u => (band i).indicator (fun q => g q.1) (u,w)) =
      (Ico (contract (w i)) (upper i w)).indicator g := by
    funext u
    rfl
  rw [eq, uniform, setIntegral_indicator measurableSet_Ico,
    inter_eq_self_of_subset_right (show Ico (contract (w i)) (upper i w) ⊆ Ioo (0:ℝ) 1 from
      fun _ t => ⟨l.trans_le t.1,t.2.trans_le b⟩),
    integral_Ico_eq_integral_Ioc, intervalIntegral.integral_of_le e]

end Ranked
