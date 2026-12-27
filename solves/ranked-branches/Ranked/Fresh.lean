import Ranked.Selector

/-!
# One fresh choice, with a test on the past

Both the test and the probability vector may depend on all the
information seen so far. We only need their joint independence of
the new uniform draw.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Ranked

def reward (j : ℕ) (x : Mark × ℝ) :=
  if select (x.2,x.1.2) = j then x.1.1 else 0

theorem reward_meas (j : ℕ) : Measurable (reward j) :=
  Measurable.ite (measurableSet_eq_fun
    (select_meas.comp (measurable_snd.prodMk measurable_fst.snd)) measurable_const)
      measurable_fst.fst measurable_const

theorem fresh_choice {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Mark} {U : Ω → ℝ}
    (m : Measurable T) (b : ∀ ω, (T ω).1 ∈ Icc (0:ℝ) 1) (h : ∀ᵐ ω ∂μ, Valid (T ω).2)
    (u : HasLaw U uniform μ) (ind : IndepFun T U μ) (j : ℕ) :
    (∫ ω, if select (U ω,(T ω).2) = j then (T ω).1 else 0 ∂μ) =
       ∫ ω, (T ω).1*(T ω).2 j ∂μ := by
  let ν := μ.map T
  have law : HasLaw T ν μ := ⟨m.aemeasurable,rfl⟩
  have : IsProbabilityMeasure ν := law.isProbabilityMeasure_iff.mp inferInstance
  have a : ∀ᵐ p ∂ν, p.1 ∈ Icc (0:ℝ) 1 :=
    (ae_map_iff m.aemeasurable (measurable_fst measurableSet_Icc)).mpr (ae_of_all _ b)
  have v : ∀ᵐ p ∂ν, Valid p.2 :=
    (ae_map_iff m.aemeasurable (measurable_snd valid_meas)).mpr h
  have ir : Integrable (reward j) (ν.prod uniform) := by
    refine bounded (reward_meas j) 1 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae a] with p hp
    unfold reward
    split
    · exact hp
    · exact ⟨le_rfl,zero_le_one⟩
  have e := (ind.hasLaw_prod law u).integral_comp (reward_meas j).aestronglyMeasurable
  have t : Measurable (fun p : Mark => p.1*p.2 j) :=
    measurable_fst.mul ((measurable_pi_apply _).comp measurable_snd)
  refine e.trans (Eq.trans ?_ (law.integral_comp t.aestronglyMeasurable).symm)
  rw [integral_prod _ ir]
  exact integral_congr_ae (v.mono fun p hv => select_integral hv j p.1)

end Ranked
