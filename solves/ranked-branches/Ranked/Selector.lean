import Ranked.Laws
import Ranked.Routing

/-!
# Sampling one child with a uniform mark

Each child gets a consecutive interval of length equal to its mass.
The default value on inputs outside the support only makes the map total.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Finset Filter
namespace Ranked

def boundary (w : Row) (j : ℕ) := ∑ k ∈ range j, w k

theorem boundary_meas (j : ℕ) : Measurable fun w => boundary w j :=
  Finset.measurable_sum _ fun _ _ => measurable_pi_apply _

def beyond (j : ℕ) (p : Mark) := p.1 < boundary p.2 (j+1)

def stopWhen (j : ℕ) (p : Mark) := beyond j p ∨ ¬∃ k, beyond k p

theorem can_stop (p : Mark) : ∃ j, stopWhen j p := by
  by_cases h : ∃ j, beyond j p
  · obtain ⟨j,hj⟩ := h
    exact ⟨j, Or.inl hj⟩
  · exact ⟨0, Or.inr h⟩

open scoped Classical in
def select (p : Mark) : ℕ := Nat.find (can_stop p)

theorem select_meas : Measurable select := by
  classical
  have m (j : ℕ) : MeasurableSet {p | beyond j p} :=
    measurableSet_lt measurable_fst ((boundary_meas _).comp measurable_snd)
  have h : MeasurableSet {p | ∃ j, beyond j p} := by
    rw [ofPred_exists]
    exact MeasurableSet.iUnion m
  exact Measurable.find (p := stopWhen) (f := fun j _ => j)
    (fun _ => measurable_const) (fun j => (m j).union h.compl) can_stop

theorem Valid.inc {w : Row} (h : Valid w) : StrictMono (boundary w) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [boundary, boundary, sum_range_succ]
  exact lt_add_of_pos_right _ (h.1 n)

theorem Valid.between {w : Row} (h : Valid w) (j : ℕ) :
    boundary w j ∈ Icc (0:ℝ) 1 :=
  ⟨sum_nonneg (fun _ _ => (h.1 _).le), h.2.summable.sum_le_tsum _ (fun i _ => (h.1 i).le)
    |>.trans_eq h.2.tsum_eq⟩

theorem Valid.select_iff {w : Row} (h : Valid w) {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (j : ℕ) : select (u,w) = j ↔ u ∈ Ico (boundary w j) (boundary w (j+1)) := by
  classical
  have e : ∃ k, beyond k (u,w) := by
    obtain ⟨n,hn⟩ := (h.2.tendsto_sum_nat.eventually (lt_mem_nhds hu.2)).exists
    exact ⟨n,lt_trans hn (h.inc (Nat.lt_succ_self _))⟩
  have hit : u < boundary w (select (u,w)+1) :=
    (Nat.find_spec (can_stop (u,w))).resolve_right (not_not.mpr e)
  have start : boundary w (select (u,w)) ≤ u := by
    cases a : select (u,w) with
    | zero => simpa [boundary] using hu.1.le
    | succ k =>
      exact le_of_not_gt fun t => Nat.find_min (can_stop (u,w))
        (show k < select (u,w) by rw [a]; omega) (Or.inl t)
  constructor
  · rintro rfl
    exact ⟨start, hit⟩
  · intro b
    exact le_antisymm (Nat.find_min' (can_stop (u,w)) (Or.inl b.2))
      (le_of_not_gt fun t => hit.not_ge (le_trans (h.inc.monotone (Nat.succ_le_of_lt t)) b.1))

theorem select_integral {w : Row} (h : Valid w) (j : ℕ) (y : ℝ) :
    (∫ u, if select (u,w) = j then y else 0 ∂uniform) = y*w j := by
  let I := Ico (boundary w j) (boundary w (j+1))
  have sub : I ⊆ Ico (0:ℝ) 1 := fun _ s =>
    ⟨(h.between _).1.trans s.1, s.2.trans_le (h.between _).2⟩
  have e : (fun u => if select (u,w) = j then y else 0) =ᵐ[uniform]
      I.indicator (fun _ => y) := by
    filter_upwards [unit_support] with u hu
    by_cases e : select (u,w) = j
    · rw [if_pos e, indicator_of_mem ((h.select_iff hu j).mp e)]
    · rw [if_neg e, indicator_of_notMem (mt (h.select_iff hu j).mpr e)]
  rw [integral_congr_ae e, uniform, ← integral_Ico_eq_integral_Ioo,
    setIntegral_indicator measurableSet_Ico, inter_eq_self_of_subset_right sub,
    setIntegral_const, Real.volume_real_Ico, boundary, boundary, sum_range_succ,
    add_sub_cancel_left, max_eq_left (h.1 j).le, smul_eq_mul, mul_comm]

end Ranked
