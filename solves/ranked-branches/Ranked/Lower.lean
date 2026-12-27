import Ranked.Schedule

/-!
# A power lower bound from the split-tree model

Choose the number L of starts first. Then put a fixed lower bound on
their initial masses outside an arbitrarily small exceptional event.
Only then let the sample size grow. No quantitative assumption on
the lower tail of a fixed rank is needed.
-/

noncomputable section
open Real MeasureTheory Filter
open scoped Topology
namespace Ranked

variable {Ω : Type*}

def poor (Z : Array Ω) (L : ℕ) (c : ℝ) :=
  {ω | ¬ ∀ (i : Fin L) a, c ≤ weight Z a [i.val] ω}

/-- Failure of the desired bound for the actual common set. -/
def small (F : Rays Ω) (n : ℕ) : Set Ω :=
  {ω | ((common F n ω).card : ℝ) < (n:ℝ)^target}

namespace Splits
variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Row}
    {Z : Array Ω} {F : Rays Ω} (A : Splits μ ν Z)
include A

theorem root_start (L : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ μ.real (poor Z L c) < ε := by
  let B := fun j : ℕ => poor Z L ((1/2:ℝ)^j)
  have m (j : ℕ) : MeasurableSet (B j) := by
    rw [show B j = {ω | ∀ (i : Fin L) a, (1/2:ℝ)^j ≤ weight Z a [i.val] ω}ᶜ from rfl]
    apply MeasurableSet.compl
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le measurable_const (A.measurable_mass _ _ _)
  have h : Antitone B := by
    intro i j e ω g w
    exact g (fun k a => le_trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) e) (w k a))
  have z : μ (⋂ j, B j) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp A.bounds)
    intro ω bad b
    have e : ∀ᶠ j : ℕ in atTop, ∀ (i : Fin L) a, (1/2:ℝ)^j ≤ weight Z a [i.val] ω := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun a => ?_
      exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2:ℝ))
        (by norm_num)).eventually (ge_mem_nhds (b a [] [i.val]).1)
    obtain ⟨j,hj⟩ := e.exists
    exact (Set.mem_iInter.mp bad j) hj
  have u := tendsto_measure_iInter_atTop (μ := μ) (s := B)
    (fun j => (m j).nullMeasurableSet) h ⟨0, by finiteness⟩
  rw [z] at u
  have l : Tendsto (fun j => μ.real (B j)) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal (by simp : (0:ENNReal) ≠ ⊤)).comp u
  obtain ⟨j, hj⟩ := (l.eventually (gt_mem_nhds hε)).exists
  exact ⟨(1/2)^j, by positivity, hj⟩

variable (R : Routing μ Z F)
include R

/-- Three errors account for the initial masses, the number of
descendants in the environment and the finite sampling step. -/
theorem errors {r d L l n : ℕ} {c : ℝ} (hc : 0 < c) (hL : 0 < L)
    (hm : 1 < mean μ Z r d)
    (enough : (n:ℝ)^target ≤ L * mean μ Z r d ^ l / 2) :
    μ.real (small F n) ≤ μ.real (poor Z L c) + 4 * spread r (mean μ Z r d) / L +
      fee r L l n (c * exp (-(d:ℝ))^l) := by
  let B := {ω | attempts Z r d L l ω < L * mean μ Z r d ^ l / 2}
  let E := anyMiss Z F r L l n (c * exp (-(d:ℝ))^l)
  have sub : small F n ⊆ poor Z L c ∪ B ∪ E := by
    intro ω h
    by_cases a : ω ∈ E
    · exact Or.inr a
    by_cases b : ω ∈ B
    · exact Or.inl (Or.inr b)
    refine Or.inl (Or.inl fun g => ?_)
    exact (not_lt.mp b).not_gt (((covered hc g a).trans_lt h).trans_le enough)
  exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans
      (add_le_add le_rfl (A.small_attempts hm hL l))) (A.miss_all R _ _ _ _ _)))

/-- Under the split and sampling laws, the intersection itself
contains at least n^(23/25) addresses with probability tending to one. -/
theorem high_probability :
    Tendsto (fun n => μ.real (small F n)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure ν := (A.law (0,[])).isProbabilityMeasure_iff.mp inferInstance
  obtain ⟨r,d,_,hd,p⟩ := A.profitable
  have hm : 1 < mean μ Z r d := (one_lt_exp_iff.mpr (mul_pos target_pos
    (show (0:ℝ) < d by positivity))).trans p
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall (fun _ =>
    ha.trans_le measureReal_nonneg), ?_⟩
  intro ε hε
  have e : 0 < ε/3 := by positivity
  obtain ⟨L, hL⟩ := exists_nat_gt (max 0 (4*spread r (mean μ Z r d)/(ε/3)))
  have hL' : 0 < L := by
    exact_mod_cast (show 0 < (L:ℝ) from (le_max_left _ _).trans_lt hL)
  have h : 4*spread r (mean μ Z r d) / L < ε/3 := by
    rw [div_lt_iff₀ (by positivity), mul_comm (ε/3)]
    exact (div_lt_iff₀ e).mp (lt_of_le_of_lt (le_max_right _ _) hL)
  obtain ⟨c,hc,hb⟩ := A.root_start L e
  filter_upwards [schedule (r := r) hc e p hL'] with n hn
  obtain ⟨l,hl,he⟩ := hn
  refine lt_of_le_of_lt (A.errors R hc hL' hm hl) ?_
  linarith only [hb, h, he]

end Splits
end Ranked
