import Sharing.Graph.PairDelivery

/-! # Closing a triangle, and the complete delivery lemma -/

namespace Frontier
open Arrival Network Finset
noncomputable section
open scoped Classical
variable {P : Book} {E : Graph} {h k i j : ℕ}

private def third (t : Ticket) : Ticket := (t.1,2)

/-- A triangle closes both old endpoints. Every label on their isolated
edge can now receive a third and final version. -/
theorem triangle_delivery (g : Frame E (h+3) 2 (h+3)) (hh : 2 ≤ h)
    (hi : i < k) (hj : j < k) (ne : i ≠ j) (ei : E k i) (ej : E k j)
    (ij : E i j) (both : before E k k = {i,j}) (edge : Supply P k {i} {j} (2*h)) :
    ∃ S, Delivery E P k h S := by
  obtain ⟨V,size,tr⟩ := edge
  have two : back E k = 2 := by simp [back,rank,both,ne]
  have sides (l) (hl : l < k) (el : E k l) : l = i ∨ l = j := by
    simpa [both] using (mem_before.mpr ⟨hl,el⟩)
  refine ⟨V.image third, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply card_image_le.trans
    rw [two,size]
    omega
  · intro t ht u hu eq
    obtain ⟨v,_,rfl⟩ := mem_image.mp ht
    obtain ⟨w,_,rfl⟩ := mem_image.mp hu
    exact Prod.ext eq rfl
  · intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    have a := tr _ hv
    have rule (l) (hl : l < k) (u) (hu : u ∈ P l) (eq : u.1 = (third v).1) :
        E k l ∧ u.2 ≠ (third v).2 := by
      rcases a.exact_at _ hl u hu eq with ⟨m,rfl⟩|⟨m,rfl⟩
      · rw [mem_singleton.mp m]; exact ⟨ei,a.binary⟩
      · rw [mem_singleton.mp m]; exact ⟨ej,a.flip.binary⟩
    refine ⟨⟨i,hi,v,a.on_left _ (by simp),rfl,a.binary,a.binary⟩, ?_, ?_⟩
    · intro l hl u hu eq
      exact iff_of_true (rule l hl u hu eq).1 (rule l hl u hu eq).2
    · intro l hl hu
      exact ((rule l hl _ hu rfl).2 rfl).elim
  · intro l hl el
    rcases sides l hl el with rfl|rfl
    · refine size ▸ card_le_card (show V ⊆ hits _ (V.image third) from ?_)
      intro t ht
      exact mem_filter.mpr ⟨(tr _ ht).on_left _ (by simp), third t,
        mem_image_of_mem _ ht, rfl, (tr _ ht).binary⟩
    · have m : #(V.image reverse) = 2*h := (card_image_of_injective _ reverse_injective).trans size
      rw [←m]
      apply card_le_card
      intro t ht
      obtain ⟨w,hw,rfl⟩ := mem_image.mp ht
      exact mem_filter.mpr ⟨(tr _ hw).on_right _ (by simp), third w,
        mem_image_of_mem _ hw, rfl, (tr _ hw).flip.binary⟩
  · intro l hl el
    rcases sides l hl el with rfl|rfl
    · exact .inl ⟨_,hj,ij,ej⟩
    · exact .inl ⟨_,hi,g.symm _ _ ij,ei⟩
  · intro l hl el zero
    rcases sides l hl el with rfl|rfl
    · have a := live_neighbor ij hj
      omega
    · have a := live_neighbor (g.symm _ _ ij) hi
      omega

theorem make_delivery (g : Frame E (h+3) 2 (h+3)) (z : Ready E P k h)
    (hh : 2 ≤ h) (hk : k < h+3) : ∃ S, Delivery E P k h S := by
  have le := g.back_le hk
  have stock := z.2 hk
  rcases (show back E k = 0 ∨ back E k = 1 ∨ back E k = 2 by omega) with zero|one|two
  · have no (i) (hi : i < k) (e : E k i) : False :=
      (live_neighbor e hi).ne zero.symm
    exact ⟨∅, by simp, fun _ a ↦ (notMem_empty _ a).elim, by simp,
      fun i hi e ↦ (no i hi e).elim, fun i hi e ↦ (no i hi e).elim, by simp⟩
  · obtain ⟨i,m⟩ := card_pos.mp (show 0 < #(before E k k) by rw [show #(before E k k) = 1 from one]; decide)
    obtain ⟨hi,e⟩ := mem_before.mp m
    obtain ⟨V,d⟩ := withdraw g stock hh hk hi e (Nat.zero_le 1)
    exact ⟨_,single_delivery g z.1 hi e one d⟩
  · obtain ⟨i,j,ne,both⟩ := card_eq_two.mp (show #(before E k k) = 2 from two)
    have x : i ∈ before E k k := by simp [both]
    have y : j ∈ before E k k := by simp [both]
    obtain ⟨hi,ei⟩ := mem_before.mp x
    obtain ⟨hj,ej⟩ := mem_before.mp y
    have il := (g.earlier (g.symm _ _ ei) hi hk).2
    have jl := (g.earlier (g.symm _ _ ej) hj hk).2
    by_cases edge : E i j
    · have ip := live_neighbor edge hj
      have jp := live_neighbor (g.symm _ _ edge) hi
      exact triangle_delivery g hh hi hj ne ei ej edge both
        (stock.short _ hi _ hj edge (by omega) (by omega)).2
    obtain ⟨V,a⟩ := withdraw g stock hh hk hi ei (le_refl 1)
    obtain ⟨W,b⟩ := withdraw g stock hh hk hj ej (le_refl 1)
    exact double_delivery g z.1 hi hj ne ei ej hh edge both a b
      (stock.pair _ hi _ hj ne il jl edge)

end
end Frontier
