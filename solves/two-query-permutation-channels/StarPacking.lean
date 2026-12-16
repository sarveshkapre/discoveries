import PeelStar

namespace Inward

open Finset
variable {α : Type*} [DecidableEq α]

/-- Every directed graph of outdegree at most one without loops has a
    family of vertex-disjoint inward stars that omits at most two edges
    per star. Each active tail has a unique target, so the number of
    nonempty stars is the cardinality of the image of the retained tails. -/
theorem star_packing (S : Finset α) (f : α → α) (loop : ∀ i ∈ S, f i ≠ i) :
    ∃ K ⊆ S, Disjoint K (K.image f) ∧ S.card ≤ K.card + 2 * (K.image f).card := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  by_cases h : S.Nonempty
  · obtain ⟨c,w,L,ne,sub,hit,avoid⟩ := peel (f:=f) h
    let R := S \ (L ∪ {c,w})
    have small : R ⊂ S := by
      refine ⟨sdiff_subset, ?_⟩
      obtain ⟨d, hd⟩ := ne
      intro contra
      exact (mem_sdiff.mp (contra (sub hd))).2 (mem_union_left _ hd)
    have sep : ∀ i ∈ R, i ∉ L ∧ i ≠ c ∧ f i ≠ c ∧ f i ∉ L := by
      intro i hi
      have g := mem_sdiff.mp hi
      have ni : i ∉ L := fun q => g.2 (mem_union_left _ q)
      have nc : i ≠ c := fun q => g.2 (mem_union_right _ (mem_insert.mpr (Or.inl q)))
      have nw : i ≠ w := fun q => g.2
        (mem_union_right _ (mem_insert.mpr (Or.inr (mem_singleton.mpr q))))
      have no := avoid i g.1 ni
      exact ⟨ni,nc,fun q => nw (no (.inl q)),fun q => nw (no (.inr q))⟩
    obtain ⟨K, ks, kd, bound⟩ := ih R small (fun i hi => loop i (small.1 hi))
    have lk : Disjoint L K := disjoint_left.mpr fun _ hl hk => (sep _ (ks hk)).1 hl
    have miss : c ∉ K.image f := by
      intro hn
      obtain ⟨i,hi,e⟩ := mem_image.mp hn
      exact (sep i (ks hi)).2.2.1 e
    have img : (L ∪ K).image f = insert c (K.image f) := by
      have const : L.image f = {c} := by
        ext j
        constructor
        · intro hn
          obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
          exact mem_singleton.mpr (hit i hi)
        · intro hj
          obtain ⟨d,hd⟩ := ne
          exact mem_image.mpr ⟨d,hd,(hit d hd).trans (mem_singleton.mp hj).symm⟩
      rw [image_union, const, singleton_union]
    refine ⟨L ∪ K,union_subset sub (Subset.trans ks small.1), ?_, ?_⟩
    · rw [img]
      apply disjoint_left.mpr
      intro i tail tgt
      rcases mem_union.mp tail with hl|hk <;> rcases mem_insert.mp tgt with rfl|im
      · exact loop i (sub hl) (hit i hl)
      · obtain ⟨j,hj,rfl⟩ := mem_image.mp im
        exact (sep j (ks hj)).2.2.2 hl
      · exact (sep i (ks hk)).2.1 rfl
      · exact disjoint_left.mp kd hk im
    · have cover : S ⊆ R ∪ (L ∪ {c,w}) := by
        intro i hi
        by_cases u : i ∈ L ∪ {c,w}
        · exact mem_union_right _ u
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,u⟩)
      have a := (card_le_card cover).trans (card_union_le _ _)
      have b := card_union_le L ({c,w} : Finset α)
      have d : ({c,w} : Finset α).card ≤ 2 := by
        simpa using card_insert_le c ({w} : Finset α)
      rw [img,card_insert_of_notMem miss,card_union_of_disjoint lk]
      omega
  · rw [not_nonempty_iff_eq_empty.mp h]
    exact ⟨∅,by simp⟩

end Inward
#print axioms Inward.star_packing
