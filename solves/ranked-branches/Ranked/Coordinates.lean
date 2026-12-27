import Ranked.Budget
import Mathlib.Probability.HasLawExists
import Mathlib.Probability.Independence.InfinitePi

/-!
# Independent coordinates

Use the ordinary infinite product probability space. Only countable
products occur in the construction below.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Ranked

/-- A uniformly distributed point in the open unit interval. -/
def uniform : Measure ℝ := volume.restrict (Ioo 0 1)

instance uniform_probability : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform, Real.volume_Ioo]

theorem unit_support : ∀ᵐ u ∂uniform, u ∈ Ioo (0:ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioo

theorem unit_integral (f : ℝ → ℝ) :
    (∫ u, f u ∂uniform) = ∫ u in (0:ℝ)..1, f u := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rfl

theorem mean_remaining : (∫ u, 1-u ∂uniform) = 1/2 := by
  have h : Integrable (fun u : ℝ => u) uniform :=
    bounded measurable_id 1 (unit_support.mono fun _ h => ⟨h.1.le,h.2.le⟩)
  rw [integral_sub (integrable_const _) h, integral_const, probReal_univ, one_smul,
    unit_integral, integral_id]
  norm_num

section
variable {ι α : Type*} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]

def iid (ι : Type*) (ν : Measure α) [IsProbabilityMeasure ν] :=
  Measure.infinitePi (fun _ : ι => ν)

instance iid_probability : IsProbabilityMeasure (iid ι ν) := by
  unfold iid
  infer_instance

theorem iid_law (i : ι) : HasLaw (fun x : ι → α => x i) ν (iid ι ν) :=
  (measurePreserving_eval_infinitePi (fun _ => ν) i).hasLaw

theorem iid_independent :
    iIndepFun (fun i (x : ι → α) => x i) (iid ι ν) :=
  iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)

abbrev dataAt (S : Set ι) : MeasurableSpace (ι → α) :=
  ⨆ i ∈ S, MeasurableSpace.comap (fun x : ι → α => x i) inferInstance

theorem read_at {S : Set ι} {i : ι} (hi : i ∈ S) :
    Measurable[dataAt S] (fun x : ι → α => x i) :=
  Measurable.of_comap_le (le_iSup₂_of_le i hi le_rfl)

theorem data_le (S : Set ι) : dataAt S ≤ (inferInstance : MeasurableSpace (ι → α)) :=
  iSup₂_le fun i _ => measurable_iff_comap_le.mp (measurable_pi_apply i)

theorem data_independent {S T : Set ι} {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {X : (ι → α) → β} {Y : (ι → α) → γ}
    (hx : Measurable[dataAt S] X) (hy : Measurable[dataAt T] Y)
    (h : Disjoint S T) : IndepFun X Y (iid ι ν) := by
  have sep := indep_iSup_of_disjoint
    (fun i => measurable_iff_comap_le.mp (measurable_pi_apply (X := fun _ : ι => α) i))
    ((iIndepFun_iff_iIndep (fun _ => inferInstance) _ _).mp (iid_independent (ν := ν) (ι := ι))) h
  exact indep_of_indep_of_le sep (measurable_iff_comap_le.mp hx) (measurable_iff_comap_le.mp hy)

end
end Ranked
