import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

open Finset

namespace A363170

/-- A window thinner than a single added weight can contain at most one subset on any chain. -/
theorem weighted_subset_window_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (width lower : ℝ)
    (hwidth : 0 ≤ width) (hw : ∀ i, width ≤ w i) :
    ((Finset.univ.powerset).filter
      (fun s : Finset ι => lower ≤ ∑ i ∈ s, w i ∧ (∑ i ∈ s, w i) < lower + width)).card ≤
      (Fintype.card ι).choose (Fintype.card ι / 2) := by
  classical
  let family := (Finset.univ.powerset).filter
    (fun s : Finset ι => lower ≤ ∑ i ∈ s, w i ∧ (∑ i ∈ s, w i) < lower + width)
  change family.card ≤ _
  apply IsAntichain.sperner
  intro s hs t ht hne hst
  have hs' := (Finset.mem_filter.mp (show s ∈ family from hs)).2.1
  have ht' := (Finset.mem_filter.mp (show t ∈ family from ht)).2.2
  have hstrict : s ⊂ t := Finset.ssubset_iff_subset_ne.mpr ⟨hst, hne⟩
  obtain ⟨i, hit, his⟩ := Finset.exists_of_ssubset hstrict
  have hle : insert i s ⊆ t := Finset.insert_subset_iff.mpr ⟨hit, hst⟩
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := w) hle
    (fun j _ _ => hwidth.trans (hw j))
  rw [Finset.sum_insert his] at hsum
  exact (not_lt_of_ge ((add_le_add (hw i) hs').trans hsum)) (by simpa [add_comm] using ht')

end A363170

#print axioms A363170.weighted_subset_window_card
