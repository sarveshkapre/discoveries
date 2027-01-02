import Sharing.Sharp.Plane
import Mathlib.Data.Nat.Prime.Infinite

/-! # Choosing directions over any sufficiently large field
-/
namespace Incidence
open Hyper Finset
open Extra (Links Early)
noncomputable section
open scoped Classical

variable {n : ℕ} [NeZero n] {T : Family n} {e f g p I : Edge n}
  {i j k v w : Fin n} {F : Type} [Field F]

theorem labels (n : ℕ) (F : Type) [Field F] [Fintype F] (q : n+2 ≤ Fintype.card F) :
    ∃ z : Fin n → F, Labels z := by
  let A : Finset F := univ \ {0,1}
  have m : Fintype.card (Fin n) ≤ Fintype.card A := by
    have c : #({0,1} : Finset F) = 2 := by simp
    rw [Fintype.card_fin,Fintype.card_coe]
    unfold A
    rw [card_sdiff_of_subset (subset_univ _),card_univ,c]
    omega
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le m
  have u (i : Fin n) : (j i).val ≠ 0 ∧ (j i).val ≠ 1 := by
    have a := (mem_sdiff.mp (j i).property).2
    simpa only [mem_insert,mem_singleton,not_or] using a
  exact ⟨fun i ↦ (j i).val,Subtype.val_injective.comp j.injective,
    fun i ↦ (u i).1,fun i ↦ (u i).2⟩

end
end Incidence
