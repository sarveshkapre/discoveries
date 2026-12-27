import Ranked.Sticks

/-!
# There is no unallocated mass

The expected uncut length after n cuts is 2⁻ⁿ. Taking the infimum
before integration shows that the limiting length vanishes almost surely.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped Topology
namespace Ranked

def Valid (w : Row) : Prop := (∀ i, 0 < w i) ∧ HasSum w 1

theorem valid_meas : MeasurableSet {w | Valid w} := by
  refine MeasurableSet.inter ?_ ?_
  · change MeasurableSet {w : Row | ∀ i, 0 < w i}
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  · exact measurableSet_tendsto (l := atTop) (𝓝 (1:ℝ))
      (f := fun s : Finset ℕ => fun w : Row => ∑ i ∈ s, w i)
      fun s => Finset.measurable_sum s fun i _ => measurable_pi_apply i

theorem Valid.le_one {w : Row} (h : Valid w) (i : ℕ) : w i ≤ 1 :=
  (h.2.summable.le_tsum i (fun j _ => (h.1 j).le)).trans_eq h.2.tsum_eq

theorem Valid.mem {w : Row} (h : Valid w) (i : ℕ) : w i ∈ Icc (0:ℝ) 1 :=
  ⟨(h.1 i).le,h.le_one i⟩

theorem cuts_inside : ∀ᵐ x ∂cuts, ∀ i, x i ∈ Ioo (0:ℝ) 1 :=
  ae_all_iff.mpr fun i =>
    ((iid_law i).measurePreserving (measurable_pi_apply i)).quasiMeasurePreserving.ae unit_support

theorem remain_mean (n : ℕ) : (∫ x, remain x n ∂cuts) = (1/2:ℝ)^n := by
  induction n with
  | zero => simp [remain]
  | succ n ih =>
    have m : Measurable fun u : ℝ => 1-u := measurable_const.sub measurable_id
    have ind := rest_indep.comp m (remain_meas n)
    have e := ind.integral_fun_mul_eq_mul_integral
      (m.comp (measurable_pi_apply 0)).aestronglyMeasurable
      ((remain_meas n).comp rest_meas).aestronglyMeasurable
    rw [(iid_law 0).integral_comp m.aestronglyMeasurable,
      rest_law.integral_comp (remain_meas n).aestronglyMeasurable,
      mean_remaining, ih, ← pow_succ'] at e
    simpa only [Function.comp_apply, remain_shift] using e

section
variable {x : Row} (h : ∀ i, x i ∈ Ioo (0:ℝ) 1)
include h

theorem remain_pos (n : ℕ) : 0 < remain x n :=
  prod_pos fun i _ => sub_pos.mpr (h i).2

theorem remain_anti : Antitone (remain x) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [remain, prod_range_succ]
  exact mul_le_of_le_one_right (remain_pos h n).le (sub_le_self _ (h n).1.le)

theorem remain_bdd : BddBelow (Set.range (remain x)) :=
  ⟨0, forall_mem_range.mpr fun i => (remain_pos h i).le⟩

theorem remain_le (n : ℕ) : remain x n ≤ 1 := by
  simpa [remain] using remain_anti h (Nat.zero_le n)

end

theorem remain_zero : ∀ᵐ x ∂cuts, (⨅ n, remain x n) = 0 := by
  let f : Row → ℝ := fun x => ⨅ n, remain x n
  have nn : 0 ≤ᵐ[cuts] f :=
    cuts_inside.mono fun _ h => le_ciInf fun n => (remain_pos h n).le
  have hf : Integrable f cuts := bounded (Measurable.iInf remain_meas) 1
    (cuts_inside.mono fun _ h => ⟨le_ciInf fun i => (remain_pos h i).le,
      (ciInf_le (remain_bdd h) 0).trans (remain_le h _)⟩)
  refine (integral_eq_zero_iff_of_nonneg_ae nn hf).mp (le_antisymm ?_ (integral_nonneg_of_ae nn))
  refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)) fun n => ?_
  rw [← remain_mean]
  exact integral_mono_ae hf (bounded (remain_meas n) 1
    (cuts_inside.mono fun _ h => ⟨(remain_pos h n).le,remain_le h n⟩))
      (cuts_inside.mono fun _ h => ciInf_le (remain_bdd h) n)

theorem remain_sum (x : Row) (n : ℕ) :
    ∑ i ∈ range n, stick x i = 1 - remain x n := by
  induction n with
  | zero => simp [remain]
  | succ n ih =>
    rw [sum_range_succ, ih, stick, remain, remain, prod_range_succ]
    ring

theorem gem_valid : ∀ᵐ x ∂gem, Valid x := by
  rw [gem, ae_map_iff stick_meas.aemeasurable valid_meas]
  filter_upwards [cuts_inside, remain_zero] with x h z
  have pos (i : ℕ) : 0 < stick x i := mul_pos (h i).1 (remain_pos h i)
  refine ⟨pos, (hasSum_iff_tendsto_nat_of_nonneg (fun i => (pos i).le) 1).mpr ?_⟩
  have t := tendsto_atTop_ciInf (remain_anti h) (remain_bdd h)
  rw [z] at t
  simp_rw [remain_sum]
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub t

end Ranked
