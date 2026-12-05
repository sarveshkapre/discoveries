import ShannonFinite

/-! Rank properties of the polymatroid dual of an entropy profile.
Only monotonicity and submodularity of the original profile are used. -/
namespace CsirmazAudit
open Finset

theorem diminishingReturns {P : Type} [DecidableEq P] {h : Finset P → ℝ}
    (mon : Monotone h) (sub : ∀ S T, h (S ∪ T) + h (S ∩ T) ≤ h S + h T)
    (S T : Finset P) (p : P) (incl : S ⊆ T) :
    h (insert p T) - h T ≤ h (insert p S) - h S := by
  by_cases m : p ∈ T
  · rw [insert_eq_of_mem m, sub_self]
    exact sub_nonneg.mpr (mon (subset_insert _ _))
  · have i : insert p S ∩ T = S := by
      ext a
      by_cases eq : a = p
      · subst a
        have ns : p ∉ S := fun x ↦ m (incl x)
        simp [m,ns]
      · simpa [eq] using (show a ∈ S ∧ a ∈ T ↔ a ∈ S from
          ⟨fun h ↦ h.1, fun h ↦ ⟨h,incl h⟩⟩)
    have u : insert p S ∪ T = insert p T := by
      rw [insert_union, union_eq_right.mpr incl]
    have b := sub (insert p S) T
    rw [i,u] at b
    linarith

def dualProfile {P : Type} [Fintype P] [DecidableEq P] (h : Finset P → ℝ) (S : Finset P) : ℝ :=
  h Sᶜ - h univ + ∑ p ∈ S, h {p}

theorem dualProfile_empty {P : Type} [Fintype P] [DecidableEq P] (h : Finset P → ℝ) :
    dualProfile h ∅ = 0 := by simp [dualProfile]

theorem dualProfile_submod {P : Type} [Fintype P] [DecidableEq P] {h : Finset P → ℝ}
    (sub : ∀ S T, h (S ∪ T) + h (S ∩ T) ≤ h S + h T) (S T : Finset P) :
    dualProfile h (S ∪ T) + dualProfile h (S ∩ T) ≤ dualProfile h S + dualProfile h T := by
  have v := sub Sᶜ Tᶜ
  have add : (∑ p ∈ S ∪ T, h {p}) + (∑ p ∈ S ∩ T, h {p}) =
      (∑ p ∈ S, h {p}) + (∑ p ∈ T, h {p}) := Finset.sum_union_inter
  simp only [dualProfile, compl_union, compl_inter]
  linarith

theorem dualProfile_step {P : Type} [Fintype P] [DecidableEq P] (h : Finset P → ℝ)
    (S : Finset P) (p : P) (fresh : p ∉ S) :
    dualProfile h (insert p S) - dualProfile h S = h {p} - (h Sᶜ - h (Sᶜ.erase p)) := by
  rw [dualProfile, dualProfile, compl_insert, Finset.sum_insert fresh]
  ring

theorem dualProfile_mono {P : Type} [Fintype P] [DecidableEq P] {h : Finset P → ℝ}
    (zero : h ∅ = 0) (mon : Monotone h)
    (sub : ∀ S T, h (S ∪ T) + h (S ∩ T) ≤ h S + h T) :
    Monotone (dualProfile h) := by
  have step (S : Finset P) (p : P) : dualProfile h S ≤ dualProfile h (insert p S) := by
    by_cases m : p ∈ S
    · rw [insert_eq_of_mem m]
    · apply sub_nonneg.mp
      rw [dualProfile_step h S p m]
      have d := diminishingReturns mon sub ∅ (Sᶜ.erase p) p (empty_subset _)
      rw [Finset.insert_erase (mem_compl.mpr m), zero, sub_zero] at d
      exact sub_nonneg.mpr d
  intro S T
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    intro incl
    by_cases eq : S = T
    · rw [eq]
    · obtain ⟨p, mp, fresh⟩ := Finset.exists_of_ssubset (ssubset_of_subset_of_ne incl eq)
      have subErase : S ⊆ T.erase p := fun x hx ↦ mem_erase.mpr
        ⟨fun e ↦ fresh (e ▸ hx), incl hx⟩
      exact (ih _ (erase_ssubset mp) subErase).trans (by simpa only [insert_erase mp] using step (T.erase p) p)

theorem dualProfile_step_le {P : Type} [Fintype P] [DecidableEq P] {h : Finset P → ℝ}
    (mon : Monotone h) (S : Finset P) (p : P) (fresh : p ∉ S) :
    dualProfile h (insert p S) - dualProfile h S ≤ h {p} := by
  rw [dualProfile_step _ S p fresh]
  have hmono : h (Sᶜ.erase p) ≤ h Sᶜ := mon (erase_subset _ _)
  linarith

#print axioms dualProfile_mono
#print axioms dualProfile_submod

end CsirmazAudit
