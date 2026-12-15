import Upper
namespace NestedCut.Four.Rect
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


abbrev Line := ℝ → Bool
def v (b : Bool) : ℝ := if b then 1 else 0
def mass (f : Line) := ∫ x, v (f x) ∂unif
def lo (a x : ℝ) : Bool := if x ≤ a then true else false
def hi (a x : ℝ) : Bool := if 1-a < x then true else false

variable {f g : Line}

lemma vint (hf : Measurable f) : Integrable (fun x => v (f x)) unif := by
  refine Integrable.of_bound ((measurable_of_countable v).comp hf).aestronglyMeasurable 1 ?_
  filter_upwards with x
  change ‖v (f x)‖ ≤ 1
  cases f x <;> norm_num [v]

lemma mass_range (hf : Measurable f) : mass f ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact integral_nonneg (by intro x; change 0 ≤ v (f x); unfold v; split <;> simp)
  · have h := integral_mono (vint hf) (integrable_const (1:ℝ))
      (by intro x; change v (f x) ≤ 1; unfold v; split <;> simp)
    simpa [mass] using h

lemma mass_mono (hf : Measurable f) (hg : Measurable g)
    (h : ∀ x, f x = true → g x = true) : mass f ≤ mass g := by
  apply integral_mono (vint hf) (vint hg)
  intro x
  change v (f x) ≤ v (g x)
  specialize h x
  cases h₁ : f x <;> cases h₂ : g x <;> simp_all [v]

lemma mlo (a : ℝ) : Measurable (lo a) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const
lemma mhi (a : ℝ) : Measurable (hi a) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) measurable_const measurable_const

lemma vol {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    unif.real (Ioc a b) = b-a := by
  have h : Ioc a b ⊆ Ioc (0:ℝ) 1 := Ioc_subset_Ioc ha hb
  rw [Measure.real_def, unif, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left h, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

lemma lo_mass {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) : mass (lo a) = a := by
  unfold mass
  calc
    _ = ∫ x, (Ioc 0 a).indicator (1 : ℝ → ℝ) x ∂unif := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with x hx
      simp [lo, v,Set.indicator,hx.1]
    _ = a := by rw [integral_indicator_one measurableSet_Ioc,vol le_rfl ha.2 ha.1,sub_zero]

lemma hi_mass {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) : mass (hi a) = a := by
  unfold mass
  calc
    _ = ∫ x, (Ioc (1-a) 1).indicator (1 : ℝ → ℝ) x ∂unif := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=(0:ℝ)) (b:=1))] with x hx
      simp [hi, v,Set.indicator,hx.2]
    _ = a := by
      rw [integral_indicator_one measurableSet_Ioc,vol (sub_nonneg.mpr ha.2) le_rfl
        (sub_le_self _ ha.1)]
      ring

lemma mass_lower (hf : Measurable f) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (h : ∀ x, x ≤ a → f x = true) : a ≤ mass f := by
  exact (lo_mass ha).symm.le.trans (mass_mono (mlo _) hf (by simpa [lo] using h))

lemma mass_upper (hf : Measurable f) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (h : ∀ x, a ≤ x → f x = false) : mass f ≤ a := by
  refine (mass_mono hf (mlo a) ?_).trans (lo_mass ha).le
  intro x hx
  simp [lo]
  by_contra! h'
  exact Bool.false_ne_true ((h x h'.le).symm.trans hx)

lemma mMass {α : Type} [MeasurableSpace α] {F : α → Line}
    (hf : Measurable (fun p : α × ℝ => F p.1 p.2)) : Measurable (fun x => mass (F x)) :=
  ((measurable_of_countable v).comp hf).stronglyMeasurable.integral_prod_right'.measurable

end
end NestedCut.Four.Rect
