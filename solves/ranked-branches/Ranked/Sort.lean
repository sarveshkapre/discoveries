import Ranked.Positions

/-!
# Measurable sorting

Define a rank by a finite witness for exactly the set of larger pieces.
The definition is measurable even on exceptional inputs. On regular
vectors it agrees with the permutation constructed above.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace Ranked

def slot (i : ℕ) : Set Mark :=
  {p | ∃ s : Finset ℕ, s.card = i ∧ ∀ j, (j ∈ s ↔ p.1 < p.2 j)}

theorem slot_meas (i : ℕ) : MeasurableSet (slot i) := by
  rw [slot, ofPred_exists]
  apply MeasurableSet.iUnion
  intro s
  by_cases hs : s.card = i
  · simp only [hs, true_and, ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    have m : MeasurableSet {p : Mark | p.1 < p.2 j} :=
      measurableSet_lt measurable_fst ((measurable_pi_apply j).comp measurable_snd)
    by_cases hj : j ∈ s
    · simpa only [hj, true_iff] using m
    · simp only [hj, false_iff]
      exact m.compl
  · simp [hs]

theorem slot_iff {p : Mark} {i : ℕ} (h : (above p.2 p.1).Finite) :
    p ∈ slot i ↔ (above p.2 p.1).ncard = i := by
  constructor
  · rintro ⟨s,hs,e⟩
    have q : above p.2 p.1 = ↑s := Set.ext fun j => (e j).symm
    rw [q, ncard_coe_finset, hs]
  · intro a
    exact ⟨h.toFinset, (ncard_eq_toFinset_card _ h).symm.trans a, fun j => h.mem_toFinset⟩

theorem Regular.in_slot {w : Row} (r : Regular w) (j i : ℕ) :
    mark j w ∈ slot i ↔ position w j = i := by
  have e : omitAt j '' above (mark j w).2 (mark j w).1 = above w (w j) := by
    ext l
    constructor
    · rintro ⟨k,hk,rfl⟩
      exact hk
    · intro h
      obtain ⟨k,rfl⟩ := omitAt_surj (j := j) (i := l)
        (fun he => by subst l; exact lt_irrefl (w j) h)
      exact ⟨k,h,rfl⟩
  have fin := r.toValid.finite (r.toValid.1 j)
  rw [← e] at fin
  rw [slot_iff (fin.of_finite_image (omitAt_inj j).injOn), position, ← e,
    ncard_image_of_injective _ (omitAt_inj j)]

def sorted (w : Row) (i : ℕ) : ℝ := ∑' j, (slot i).indicator Prod.fst (mark j w)

theorem sorted_meas : Measurable sorted :=
  measurable_pi_iff.mpr fun i => Measurable.tsum fun j =>
    (measurable_fst.indicator (slot_meas i)).comp (mark_meas j)

theorem Regular.perm {w : Row} (r : Regular w) : sorted w = w ∘ r.orderEquiv := by
  funext i
  rw [sorted, tsum_eq_single (r.orderEquiv i)]
  · rw [indicator_of_mem ((r.in_slot _ _).mpr (r.pos_order i))]
    rfl
  · intro j hj
    exact indicator_of_notMem (fun hj' => hj (r.pos_inj
      (((r.in_slot _ _).mp hj').trans (r.pos_order i).symm))) _

theorem Regular.sorted_valid {w : Row} (r : Regular w) : Valid (sorted w) := by
  rw [r.perm]
  exact ⟨fun _ => r.toValid.1 _, r.orderEquiv.hasSum_iff.mpr r.toValid.2⟩

theorem Regular.sorted_anti {w : Row} (r : Regular w) : StrictAnti (sorted w) := by
  rw [r.perm]
  exact r.order_anti

/-- The decreasing rearrangement of the uniform stick lengths. -/
def pd : Measure Row := gem.map sorted

theorem sorted_law : HasLaw sorted pd gem := ⟨sorted_meas.aemeasurable,rfl⟩

instance pd_probability : IsProbabilityMeasure pd :=
  sorted_law.isProbabilityMeasure_iff.mp inferInstance

theorem pd_valid : ∀ᵐ w ∂pd, Valid w := by
  rw [pd, ae_map_iff sorted_meas.aemeasurable valid_meas]
  exact gem_regular.mono fun _ r => r.sorted_valid

theorem pd_anti : ∀ᵐ w ∂pd, Antitone w := by
  refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  by_cases ij : i ≤ j
  · have a : ∀ᵐ w ∂pd, w j ≤ w i := by
      rw [pd, ae_map_iff sorted_meas.aemeasurable
        (measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i))]
      exact gem_regular.mono fun _ r => r.sorted_anti.antitone ij
    exact a.mono fun _ h _ => h
  · exact ae_of_all _ fun _ h => (ij h).elim

end Ranked
