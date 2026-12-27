import Ranked.Shift

/-!
# Size-biased deletion from first principles

For every bounded nonnegative test, choosing a piece in proportion
to its size gives the same joint law as marking the first piece.
The rest retain their relative order. The error after n terms is
at most the original test bound divided by 2ⁿ.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped Topology
namespace Ranked.Probe
variable {f : Mark → ℝ} {C : ℝ} (h : Probe f C)
include h

theorem error (n : ℕ) :
    first f - ∑ j ∈ range n, term f j ∈ Set.Icc (0:ℝ) ((1/2)^n*C) := by
  induction n generalizing f C with
  | zero => simpa using h.first_mem
  | succ n ih =>
    rw [sum_range_succ', add_comm _ (term f 0), ← sub_sub, h.shift, pow_succ, mul_assoc]
    simp_rw [h.later]
    exact ih h.iter

theorem series : HasSum (term f) (first f) := by
  refine (hasSum_iff_tendsto_nat_of_nonneg h.term_nonneg _).mpr ?_
  have t := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)).mul_const C
  rw [zero_mul] at t
  have s := tendsto_of_tendsto_of_tendsto_of_le_of_le
    (f := fun n => first f - ∑ j ∈ range n, term f j)
    tendsto_const_nhds t (fun n => (h.error n).1) (fun n => (h.error n).2)
  simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := first f)).sub s

theorem size_biased :
    (∫ w : Row, ∑' j, w j * f (mark j w) ∂gem) =
      ∫ u, ∫ w, f (u,scaled (1-u) w) ∂gem ∂uniform := by
  have s : Summable fun j => ∫ w : Row, ‖w j*f (mark j w)‖ ∂gem := by
    refine h.series.summable.congr fun j => integral_congr_ae ?_
    exact gem_valid.mono fun _ hw =>
      (Real.norm_of_nonneg (mul_nonneg (hw.mem j).1 (h.bounds _).1)).symm
  have e := integral_tsum_of_summable_integral_norm h.term_int s
  refine e.symm.trans (h.series.tsum_eq.trans ?_)
  rw [first, peel_bounded (f := fun w => f (mark 0 w))
    (h.meas.comp (mark_meas 0)) (fun _ => h.bounds _)]
  simp_rw [first_mark]

end Ranked.Probe
