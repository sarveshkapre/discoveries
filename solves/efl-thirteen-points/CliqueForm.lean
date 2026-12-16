import CensusTransfer

namespace Thirteen

variable {α : Type} [DecidableEq α]

def support (C : Point → Finset α) (x : α) : Block :=
  Finset.univ.filter fun u => x ∈ C u

@[simp] theorem membership {C : Point → Finset α} {x : α} {u : Point} :
    u ∈ support C x ↔ x ∈ C u := by simp [support]

def Separate (C : Point → Finset α) : Prop :=
  ∀ i j, i ≠ j → ∀ x ∈ C i, x ∈ C j → ∀ y ∈ C i, y ∈ C j → x=y

theorem support_linear {C : Point → Finset α} (sep : Separate C) :
    Linear (Set.range (support C)) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ i hi hi' j hj hj' hne
  rw [sep i j hne x (membership.mp hi) (membership.mp hj) y
    (membership.mp hi') (membership.mp hj')]

theorem local_palette {C : Point → Finset α} (sep : Separate C) (i : Point)
    (size : (C i).card=13) {c : Block → Point}
    (hc : Proper (Set.range (support C)) c) :
    ∃ g : α → Point, Set.InjOn g (C i) ∧
      ∀ x ∈ C i, 2 ≤ (support C x).card → g x = c (support C x) := by
  let A := {x : ↥(C i) | 2 ≤ (support C x.val).card}
  let f (x : ↥(C i)) := c (support C x.val)
  have hf : Set.InjOn f A := by
    intro x hx y _ he
    have hs := hc _ (Set.mem_range_self x.val) _ (Set.mem_range_self y.val) i
      (membership.mpr x.property) (membership.mpr y.property) he
    obtain ⟨j,hj,ne⟩ := Finset.exists_mem_ne (show 1 < (support C x.val).card from hx) i
    have hj' : j ∈ support C y.val := hs ▸ hj
    apply Subtype.ext
    exact sep j i ne x (membership.mp hj) x.property y (membership.mp hj') y.property
  let t := (Finset.univ : Block)
  have he : Fintype.card ↥(C i) = t.card := by simp [size,t,Point]
  have ht : Set.MapsTo f A t := fun _ _ => Finset.mem_univ _
  obtain ⟨p,hp⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq he ht hf
  let g (x : α) : Point := if h : x ∈ C i then (p ⟨x,h⟩).val else 0
  have hg (x) (hx : x ∈ C i) : g x = (p ⟨x,hx⟩).val := dite_eq_left hx
  refine ⟨g,?_,?_⟩
  · intro x hx y hy eq
    rw [hg x hx,hg y hy] at eq
    exact congrArg Subtype.val (p.injective (Subtype.ext eq))
  · intro x hx h₂
    exact (hg x hx).trans (hp ⟨x,hx⟩ h₂)

theorem cliques {C : Point → Finset α} (sep : Separate C)
    (size : ∀ i, (C i).card=13) (h : ∀ H, Linear H → Colorable H) :
    ∃ f : α → Point, ∀ i, Set.InjOn f (C i) := by
  obtain ⟨c,hc⟩ := h _ (support_linear sep)
  choose g inj agree using fun i => local_palette sep i (size i) hc
  let f (x : α) : Point := if 2 ≤ (support C x).card then c (support C x)
    else ∑ i ∈ support C x, g i x
  have hf (i) (x) (hx : x ∈ C i) : f x = g i x := by
    unfold f
    split
    · exact (agree i x hx (by assumption)).symm
    · rw [singleton_at (membership.mpr hx) (by assumption),Finset.sum_singleton]
  refine ⟨f,?_⟩
  intro i x hx y hy he
  exact inj i hx hy ((hf i x hx).symm.trans (he.trans (hf i y hy)))

theorem clique_form {R : Set ListOfBlocks} (base : ∅ ∈ R)
    (bal : Balance (included R)) (col : colored R) (C : Point → Finset α)
    (sep : Separate C) (size : ∀ i, (C i).card=13) :
    ∃ f : α → Point, ∀ i, Set.InjOn f (C i) :=
  cliques sep size (from_census base bal col)

end Thirteen
#print axioms Thirteen.support_linear
#print axioms Thirteen.local_palette
#print axioms Thirteen.clique_form
