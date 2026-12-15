import PackingBound

/-!
A necessary configuration for replacing old blocks with fresh ones.
The finite searches for a particular 58-point incidence structure are separate.
-/
namespace SixPointPacking
open Finset

variable {v b : ℕ} (P : Packing v b)

def Packing.owners (w : Finset (Fin v)) : Finset (Fin b) :=
  univ.filter fun j => 2 ≤ (w ∩ P.block j).card

/-- If one block has a maximum conflict count, every other block must share
enough owners with it. The statement also retains the *joint* deletion budget. -/
theorem anchor {k : ℕ} (hk : 0 < k)
    (D : Finset (Fin b)) (hD : D.card ≤ k)
    (W : Finset (Finset (Fin v))) (hn : k ≤ W.card)
    (hs : ∀ w ∈ W, w.card = 6)
    (hf : ∀ w ∈ W, ∀ j, w ≠ P.block j)
    (hp : ∀ w ∈ W, ∀ z ∈ W, w ≠ z → (w ∩ z).card ≤ 1)
    (hr : ∀ w ∈ W, ∀ j, j ∉ D → (w ∩ P.block j).card ≤ 1) :
    ∃ a ∈ W, ∃ U ⊆ W,
      a.card = 6 ∧ (∀ j, a ≠ P.block j) ∧ a ∉ U ∧ k-1 ≤ U.card ∧
      P.owners a ∪ U.biUnion P.owners ⊆ D ∧
      (∀ z ∈ U, z.card = 6 ∧ (∀ j, z ≠ P.block j) ∧ (a ∩ z).card ≤ 1 ∧
        (P.owners z).card ≤ (P.owners a).card ∧
        (P.owners a).card + (P.owners z).card ≤ k + (P.owners a ∩ P.owners z).card) ∧
      (∀ z ∈ U, ∀ y ∈ U, z ≠ y → (z ∩ y).card ≤ 1) := by
  have sub (w) (hw : w ∈ W) : P.owners w ⊆ D := by
    intro j hj
    have h := (mem_filter.mp hj).2
    by_contra no
    have := hr w hw j no
    omega
  obtain ⟨a, ha, hmax⟩ := W.exists_max_image (fun x => (P.owners x).card)
    (card_pos.mp (hk.trans_le hn))
  have rem : W.erase a ⊆ W := erase_subset a W
  refine ⟨a, ha, W.erase a, rem, hs a ha, hf a ha, notMem_erase _ _, ?_, ?_, ?_, ?_⟩
  · rw [card_erase_of_mem ha]; omega
  · apply union_subset (sub a ha)
    intro j hj
    obtain ⟨z,hz,hj⟩ := mem_biUnion.mp hj
    exact sub z (rem hz) hj
  · intro z hz
    have hzw := rem hz
    have hne := (mem_erase.mp hz).1
    refine ⟨hs z hzw, hf z hzw, hp a ha z hzw (Ne.symm hne), hmax z hzw, ?_⟩
    have hle := (card_le_card (union_subset (sub a ha) (sub z hzw))).trans hD
    have hc := card_union_add_card_inter (P.owners a) (P.owners z)
    omega
  · intro z hz y hy
    exact hp z (rem hz) y (rem hy)

/-- Removing common blocks from any proposed improvement leaves at least
as many fresh blocks as missing blocks. -/
theorem fresh_card {α : Type*} [DecidableEq α] (old proposed : Finset α)
    (h : old.card ≤ proposed.card) :
    (old \ proposed).card ≤ (proposed \ old).card := by
  rw [card_sdiff, card_sdiff, inter_comm proposed old]
  omega

end SixPointPacking

#print axioms SixPointPacking.anchor
#print axioms SixPointPacking.fresh_card
