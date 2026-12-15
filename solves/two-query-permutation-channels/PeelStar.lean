import Mathlib.Data.Finset.Card

/- A loop-free directed graph of outdegree at most one is specified by a
   finite set of active tails S and their target map f. A set K of tails
   describes disjoint inward stars exactly when it misses its own image. -/
namespace Inward

open Finset
variable {α : Type*} [DecidableEq α]

/-- If every vertex receiving an edge receives one from a non-leaf,
    the targets are all active and the internal map is one-to-one. -/
theorem internal {f : α → α} {S : Finset α}
    (all : ∀ c ∈ S.image f, ∃ a ∈ S.image f, a ∈ S ∧ f a = c) :
    S.image f ⊆ S ∧ Set.InjOn f ↑(S.image f) := by
  let T := S.image f
  let U := T ∩ S
  have sur : U.image f = T := by
    ext c
    constructor
    · intro h
      obtain ⟨u, hu, rfl⟩ := mem_image.mp h
      exact mem_image_of_mem f (mem_inter.mp hu).2
    · intro h
      obtain ⟨a, ha, hs, e⟩ := all c h
      exact mem_image.mpr ⟨a, mem_inter.mpr ⟨ha,hs⟩, e⟩
  have eq : U = T := eq_of_subset_of_card_le inter_subset_left
    (by simpa only [sur] using (card_image_le (f := f) (s := U)))
  have sub : T ⊆ S := by
    rw [← eq]
    exact inter_subset_right
  have one : (T.image f).card = T.card := by rw [← eq, sur, eq]
  exact ⟨sub, card_image_iff.mp one⟩

/-- Remove one star. Apart from the outgoing edge of its center c, at
    most one further tail w outside the leaves can hit the removed vertices. -/
theorem peel {f : α → α} {S : Finset α} (ne : S.Nonempty) :
    ∃ (c w : α) (L : Finset α), L.Nonempty ∧ L ⊆ S ∧
      (∀ i ∈ L, f i = c) ∧
      (∀ i ∈ S, i ∉ L → f i = c ∨ f i ∈ L → i = w) := by
  let T := S.image f
  by_cases h : ∀ c ∈ T, ∃ a ∈ T, a ∈ S ∧ f a = c
  · obtain ⟨sub, hinj⟩ := internal h
    by_cases eq : S ⊆ T
    · obtain ⟨d, hd⟩ := ne
      obtain ⟨w, _, hw, ew⟩ := h d (eq hd)
      refine ⟨f d,w,{d}, singleton_nonempty _, singleton_subset_iff.mpr hd,
        fun i hi => congrArg f (mem_singleton.mp hi), ?_⟩
      intro i hi nL act
      rcases act with e|e
      · exact (nL (mem_singleton.mpr (hinj (eq hi) (eq hd) e))).elim
      · exact hinj (eq hi) (eq hw) ((mem_singleton.mp e).trans ew.symm)
    · obtain ⟨d, hd, nd⟩ := not_subset.mp eq
      obtain ⟨w, wt, _, ew⟩ := h (f d) (mem_image_of_mem f hd)
      let L := S.filter (fun i => f i = f d ∧ i ∉ T)
      refine ⟨f d,w,L,⟨d, mem_filter.mpr ⟨hd,rfl,nd⟩⟩,filter_subset _ _,
        fun i hi => (mem_filter.mp hi).2.1, ?_⟩
      intro i hi nL act
      rcases act with e|e
      · by_cases it : i ∈ T
        · exact hinj it wt (e.trans ew.symm)
        · exact (nL (mem_filter.mpr ⟨hi,e,it⟩)).elim
      · exact ((mem_filter.mp e).2.2 (mem_image_of_mem f hi)).elim
  · simp only [not_forall] at h
    obtain ⟨c, ct, none⟩ := h
    obtain ⟨d, hd, ed⟩ := mem_image.mp ct
    let L := S.filter (fun i => f i = c)
    refine ⟨c,c,L,⟨d, mem_filter.mpr ⟨hd,ed⟩⟩,filter_subset _ _,
      fun _ hi => (mem_filter.mp hi).2, ?_⟩
    intro i hi nL act
    rcases act with e|e
    · exact (nL (mem_filter.mpr ⟨hi,e⟩)).elim
    · exact (none ⟨f i,mem_image_of_mem f hi,mem_filter.mp e⟩).elim

end Inward
#print axioms Inward.internal
#print axioms Inward.peel
