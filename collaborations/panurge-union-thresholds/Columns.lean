import Mathlib.Combinatorics.Colex
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Push
open Finset
namespace Panurge

abbrev Family := Finset (Finset ℕ)
def Closed (F : Family) := ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F
def Works (c k s : ℕ) := ∀ F : Family, Closed F →
  s ≤ (F.filter fun A => k ≤ A.card).card →
  ∃ T ⊆ F, T.card = c ∧ ∃ K : Finset ℕ, k ≤ K.card ∧ ∀ A ∈ T, K ⊆ A

structure Model (k t : ℕ) where
  U : Finset ℕ
  G : Family
  ground : ∀ A ∈ G, A ⊆ U
  empty : ∅ ∈ G
  meet : ∀ A ∈ G, ∀ B ∈ G, A ∩ B ∈ G
  live : ∀ x ∈ U, ∃ A ∈ G, x ∈ A
  sep : ∀ x ∈ U, ∀ y ∈ U, (∀ A ∈ G, x ∈ A ↔ y ∈ A) → x = y
  cap : ∀ W ⊆ U, W.card + k ≤ U.card ∨ W ∈ G →
    (G.filter fun B => B ⊆ W).card ≤ t

variable {F : Family} {k t : ℕ}

def reflects (F : Family) (U : Finset ℕ) :=
  ∀ A ∈ F, ∀ B ∈ F, U \ B ⊆ U \ A → A ⊆ B

lemma columns (F : Family) : ∃ U : Finset ℕ, reflects F U ∧
    ∀ x ∈ U, ∃ A ∈ F, ∃ B ∈ F, x ∈ A ∧ x ∉ B ∧
    ∀ y ∈ U, y ∈ A → y ∉ B → y = x := by
  classical
  let V := F.biUnion id
  have hv : reflects F V := by
    intro A ha B hb h i hi
    have hv : i ∈ V := mem_biUnion.mpr ⟨A,ha,hi⟩
    by_contra hni
    exact (mem_sdiff.mp (h (mem_sdiff.mpr ⟨hv,hni⟩))).2 hi
  obtain ⟨U,hu,hmin⟩ := exists_min_image (V.powerset.filter (reflects F)) card
    ⟨V,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hv⟩⟩
  obtain ⟨sub,refl⟩ := mem_filter.mp hu
  refine ⟨U,refl,?_⟩
  intro x hx
  have hbad : ¬ reflects F (U.erase x) := by
    intro hh
    have hm := hmin (U.erase x) (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans (mem_powerset.mp sub)),hh⟩)
    exact (card_erase_lt_of_mem hx).not_ge hm
  unfold reflects at hbad
  push Not at hbad
  obtain ⟨A,ha,B,hb,hsub,hfail⟩ := hbad
  have uniq : ∀ y ∈ U, y ∈ A → y ∉ B → y = x := by
    intro y hy ya yb
    by_contra ne
    exact (mem_sdiff.mp (hsub (mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,hy⟩,yb⟩))).2 ya
  have no := mt (refl A ha B hb) hfail
  obtain ⟨y,h1,h2⟩ := not_subset.mp no
  obtain ⟨hy,yb⟩ := mem_sdiff.mp h1
  have ya : y ∈ A := by grind
  exact ⟨A,ha,B,hb,uniq y hy ya yb ▸ ya,uniq y hy ya yb ▸ yb,uniq⟩

lemma compress (hf : Closed F) (hne : F.Nonempty)
    (large : ∀ A ∈ F, k ≤ A.card)
    (safe : ∀ K : Finset ℕ, K.card = k → (F.filter fun A => K ⊆ A).card ≤ t) :
    ∃ M : Model k t, M.G.card = F.card := by
  obtain ⟨U,hr,essential⟩ := columns F
  let f := fun A => U \ A
  let G := F.image f
  have inj : Set.InjOn f ↑F := by
    intro A ha B hb e
    exact Subset.antisymm (hr _ ha _ hb (ge_of_eq e)) (hr _ hb _ ha (le_of_eq e))
  have top : ∅ ∈ G := by
    obtain ⟨A,ha,hm⟩ := exists_max_image F card hne
    refine mem_image.mpr ⟨A,ha,sdiff_eq_empty_iff_subset.mpr ?_⟩
    intro x hx
    obtain ⟨B,hb,_,_,h,_,_⟩ := essential x hx
    have e := eq_of_subset_of_card_le (subset_union_left (s₁ := A) (s₂ := B))
      (hm _ (hf A ha B hb))
    exact e.symm ▸ (mem_union_right A h)
  have cap : ∀ W ⊆ U, W.card + k ≤ U.card ∨ W ∈ G →
      (G.filter fun B => B ⊆ W).card ≤ t := by
    intro W hw cond
    have witness : ∃ K : Finset ℕ, K.card = k ∧ ∀ A ∈ F, f A ⊆ W → K ⊆ A := by
      rcases cond with h|h
      · obtain ⟨K,hK,hc⟩ := exists_subset_card_eq
          (show k ≤ (U \ W).card by rw [card_sdiff_of_subset hw]; omega)
        exact ⟨K,hc,by unfold f; grind⟩
      · obtain ⟨B,hb,rfl⟩ := mem_image.mp h
        obtain ⟨K,hK,hc⟩ := exists_subset_card_eq (large B hb)
        exact ⟨K,hc,fun A ha h => hK.trans (hr _ hb _ ha h)⟩
    obtain ⟨K,hc,sub⟩ := witness
    have hsub : (G.filter fun B => B ⊆ W) ⊆ (F.filter fun A => K ⊆ A).image f := by
      intro B hb
      obtain ⟨h1,h2⟩ := mem_filter.mp hb
      obtain ⟨A,ha,rfl⟩ := mem_image.mp h1
      exact mem_image.mpr ⟨A,mem_filter.mpr ⟨ha,sub A ha h2⟩,rfl⟩
    exact (card_le_card hsub).trans (card_image_le.trans (safe K hc))
  refine ⟨⟨U,G,?_,top,?_,?_,?_,cap⟩,card_image_of_injOn inj⟩
  · intro A ha
    obtain ⟨B,_,rfl⟩ := mem_image.mp ha
    exact sdiff_subset
  · intro A ha B hb
    obtain ⟨C,hc,rfl⟩ := mem_image.mp ha
    obtain ⟨D,hd,rfl⟩ := mem_image.mp hb
    exact mem_image.mpr ⟨_,hf C hc D hd,by unfold f; ext; grind⟩
  · intro x hx
    obtain ⟨_,_,B,hb,_,hn,_⟩ := essential x hx
    exact ⟨f B,mem_image_of_mem f hb,mem_sdiff.mpr ⟨hx,hn⟩⟩
  · intro x hx y hy e
    obtain ⟨A,ha,B,hb,xa,xb,uniq⟩ := essential x hx
    have h1 := e (f A) (mem_image_of_mem f ha)
    have h2 := e (f B) (mem_image_of_mem f hb)
    unfold f at h1 h2
    exact (uniq y hy (by grind) (by grind)).symm

end Panurge
