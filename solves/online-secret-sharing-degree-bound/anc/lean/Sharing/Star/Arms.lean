import Sharing.Star.Relabel

/-! # An indistinguishable pool with d possible leaves
-/
namespace StarPrefix
open Finset Hyper CsirmazAudit OnlineSharing
noncomputable section
open scoped Classical
variable {n d : ℕ} {T : Family n} {B U L Q A : Edge n} {x : Fin n}

/-- All of U and B can appear before anything is known. Once x is
added, one of the marked leaves L is necessary and sufficient,
in the presence of B. There are no assumptions on later groups. -/
structure Arms (T : Family n) (B U L : Edge n) (x : Fin n) : Prop where
  old : ¬wins T (U ∪ B)
  split : Disjoint U B
  center : x ∉ U ∪ B
  sides : L ⊆ U
  yes : ∀ i ∈ L, wins T (insert i (insert x B))
  no : ¬wins T (insert x ((U \ L) ∪ B))

theorem Arms.choose (p : Arms T B U L x) (g : Equiv.Perm (Fin n))
    (s : A ⊆ U.map g.toEmbedding) (c : #A = #L) :
    ∃ f : Equiv.Perm (Fin n), Arms (permute f T) (B.map g.toEmbedding) (U.map g.toEmbedding) A (g x) := by
  obtain ⟨a,ma,mu,fix⟩ := arrange s (map_subset_map.mpr p.sides)
    (by rw [card_map,c])
  let f := a.trans g.symm
  have back (R V : Edge n) (same : R.map a.toEmbedding = V.map g.toEmbedding) :
      R.map f.toEmbedding = V := by
    change R.map (a.toEmbedding.trans g.symm.toEmbedding) = V
    rw [← map_map,same]
    ext z
    simp [mem_map_equiv]
  have onU := back _ _ mu
  have onL := back _ _ ma
  have onB : (B.map g.toEmbedding).map f.toEmbedding = B := by
    apply back
    ext z
    constructor
    · intro m
      obtain ⟨v,hv,rfl⟩ := mem_map.mp m
      have out : v ∉ U.map g.toEmbedding := by
        rw [mem_map_equiv] at hv ⊢
        exact fun u ↦ disjoint_left.mp p.split u hv
      rwa [Equiv.coe_toEmbedding,fix _ out]
    intro m
    have out : z ∉ U.map g.toEmbedding := by
      rw [mem_map_equiv] at m ⊢
      exact fun u ↦ disjoint_left.mp p.split u m
    exact mem_map.mpr ⟨z,m,fix z out⟩
  have away := p.center
  have out : g x ∉ U.map g.toEmbedding ∪ B.map g.toEmbedding := by
    simpa [mem_map_equiv] using away
  have onX : f (g x) = x := by
    change g.symm (a (g x)) = _
    rw [fix _ (fun m ↦ out (mem_union_left _ m)),Equiv.symm_apply_apply]
  refine ⟨f,?_,?_,out,s,?_,?_⟩
  · rw [qualified,map_union,onU,onB]
    exact p.old
  · apply disjoint_left.mpr
    intro v u q
    exact disjoint_left.mp p.split (mem_map_equiv.mp u) (mem_map_equiv.mp q)
  · intro i m
    rw [qualified,map_insert,map_insert,Equiv.coe_toEmbedding,onX,onB]
    exact p.yes _ (onL ▸ mem_map.mpr ⟨i,m,rfl⟩)
  rw [qualified,map_insert,map_union,Finset.map_sdiff,onU,onL,onB,Equiv.coe_toEmbedding,onX]
  exact p.no

def Early (B U : Edge n) := ∀ i ∈ U ∪ B, ∀ j ≤ i, j ∈ U ∪ B

theorem Arms.order (p : Arms T B U L x) :
    ∃ g : Equiv.Perm (Fin n), Early (B.map g.toEmbedding) (U.map g.toEmbedding) := by
  have less : #(U ∪ B) < n := by
    have sub : U ∪ B ⊂ univ := ⟨subset_univ _,fun s ↦ p.center (s (mem_univ _))⟩
    simpa using card_lt_card sub
  obtain ⟨g,hg⟩ := initial _ less
  rw [map_union] at hg
  exact ⟨g,hg⟩

end
end StarPrefix
