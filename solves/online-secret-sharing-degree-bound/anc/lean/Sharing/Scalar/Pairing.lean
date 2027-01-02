import Sharing.Model.Reserves

/-! # Pair off all the completed groups

Retain the larger half. Assign each of the remaining groups to a
different retained group. All choices depend on the finite batch alone.
-/

namespace Extra
open Finset
noncomputable section
variable {α : Type} [DecidableEq α]

structure Pairing (A : Finset α) where
  keep : Finset α
  sub : keep ⊆ A
  size : #keep = (#A + 1) / 2
  assign : α → α
  stays : ∀ a ∈ keep, assign a = a
  goes : ∀ a ∈ A, assign a ∈ keep
  separate : Set.InjOn assign ↑(A \ keep)

private theorem possible (A : Finset α) : Nonempty (Pairing A) := by
  obtain ⟨B,sub,cnt⟩ := exists_subset_card_eq (show (#A + 1) / 2 ≤ #A by omega)
  have le : #(A \ B) ≤ #B := by rw [card_sdiff_of_subset sub]; omega
  obtain ⟨C,sub',cnt'⟩ := exists_subset_card_eq le
  let h : (A \ B : Finset α) ≃ C := Fintype.equivOfCardEq (by
    rw [Fintype.card_coe,Fintype.card_coe,cnt'])
  let f (a : α) := if m : a ∈ A \ B then (h ⟨a,m⟩).val else a
  refine ⟨B,sub,cnt,f,?_,?_,?_⟩
  · intro a ha
    exact dif_neg (fun h ↦ (mem_sdiff.mp h).2 ha)
  · intro a ha
    by_cases m : a ∈ A \ B
    · rw [show f a = _ from dif_pos m]
      exact sub' (h ⟨a,m⟩).property
    rw [show f a = _ from dif_neg m]
    exact by_contra (fun n ↦ m (mem_sdiff.mpr ⟨ha,n⟩))
  intro a ha b hb eq
  change a ∈ A \ B at ha
  change b ∈ A \ B at hb
  unfold f at eq
  rw [dif_pos ha,dif_pos hb] at eq
  exact congrArg Subtype.val (h.injective (Subtype.ext eq))

def pairing (A : Finset α) : Pairing A := (possible A).some

namespace Pairing
variable {A : Finset α} (D : Pairing A) (a : α)
def paired : Prop := ∃ b ∈ A \ D.keep, D.assign b = a
open scoped Classical
def mate : α := if h : D.paired a then h.choose else a

theorem partner (h : D.paired a) :
    D.mate a ∈ A \ D.keep ∧ D.assign (D.mate a) = a := by
  rw [mate,dif_pos h]
  exact h.choose_spec

theorem paired_at {b : α} (h : b ∈ A \ D.keep) : D.paired (D.assign b) :=
  ⟨b,h,rfl⟩

theorem back {b : α} (h : b ∈ A \ D.keep) : D.mate (D.assign b) = b := by
  have j := D.partner _ (D.paired_at h)
  exact D.separate j.1 h j.2

end Pairing
end
end Extra
