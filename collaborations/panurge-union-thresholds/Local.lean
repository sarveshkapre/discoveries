import Layers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
open Finset
namespace Panurge
abbrev Pt := Finset ℕ

structure Scene (r u v : ℕ) where
  k : ℕ
  m : Model k (2^(r+1)+u)
  room : m.U.card = k+(r+1)+v
  slack : u ≤ r
  positive : 0 < v
  small : v ≤ u
  rank : ∀ A ∈ m.D, A.card ≤ r+1
  large : H (k+(r+1)) (r+1)+u < m.D.card

namespace Scene
variable {r u v : ℕ} (S : Scene r u v) {A B W P : Pt} {z x y : ℕ}
abbrev U := S.m.U
noncomputable abbrev D := S.m.D
abbrev cl := S.m.cl
noncomputable def adj (x : ℕ) := S.U.filter fun y => y ≠ x ∧ ({x,y} : Pt) ∉ S.D

lemma sub (ha : A ∈ S.D) : A ⊆ S.U := (S.m.gen.mp ha).1
lemma act (ha : A ∈ S.D) : S.cl A ∈ S.m.G := (S.m.gen.mp ha).2.1

lemma excess (ha : A ∈ S.D) (hc : A.card = r+1)
    (hw : W ⊆ S.U) (cost : W.card ≤ r+1+v ∨ W ∈ S.m.G)
    (h : S.cl A ⊆ W) {E : Family}
    (he : ∀ C ∈ E, C ∈ S.D ∧ S.cl C ⊆ W ∧ ¬ C ⊆ A) :
    E.card ≤ u := by
  have hd : Disjoint A.powerset E := disjoint_left.mpr fun C hC hE =>
    (he C hE).2.2 (mem_powerset.mp hC)
  have sub : A.powerset ∪ E ⊆ S.D.filter fun C => S.cl C ⊆ W := by
    intro C hC
    rcases mem_union.mp hC with h1|h2
    · have hca := mem_powerset.mp h1
      exact mem_filter.mpr ⟨S.m.lower hca ha,
        (S.m.least (S.act ha) (hca.trans (S.m.ext (S.sub ha)))).trans h⟩
    · exact mem_filter.mpr ⟨(he _ h2).1,(he _ h2).2.1⟩
  have hl := card_le_card sub
  rw [card_union_of_disjoint hd,card_powerset,hc] at hl
  have room := S.room
  have bound := S.m.charge hw (cost.imp_left (by intro; omega))
  unfold D cl at hl
  omega

lemma star (ha : A ∈ S.D) (hc : A.card = r+1) (hw : W ⊆ S.U)
    (cost : W.card ≤ r+1+v ∨ W ∈ S.m.G) (h : S.cl A ⊆ W)
    (hz : z ∉ A) (hzu : z ∈ S.U) (hzw : S.cl {z} ⊆ W)
    (hb : B.card = r) (hba : B ⊆ A)
    (pairs : ∀ i ∈ B, ({z,i} : Pt) ∈ S.D ∧ S.cl {z,i} ⊆ W) : False := by
  let I := B.image fun i => ({z,i} : Pt)
  have hi : I.card = r := by
    have inj : Set.InjOn (fun i => ({z,i} : Pt)) ↑B := by
      intro i h1 j h2 e
      dsimp only at e
      have hh : i ∈ ({z,j} : Pt) := by rw [← e]; simp
      have ni : i ≠ z := by intro he; exact hz (he ▸ hba h1)
      simpa [ni] using hh
    exact (card_image_of_injOn inj).trans hb
  have hn : ({z} : Pt) ∉ I := by
    intro hs
    obtain ⟨i,hi',e⟩ := mem_image.mp hs
    have hh : i ∈ ({z} : Pt) := by rw [← e]; simp
    exact hz ((mem_singleton.mp hh) ▸ hba hi')
  have hh := S.excess ha hc hw cost h (E := insert {z} I) (by
    intro C hC
    rcases mem_insert.mp hC with rfl|hC
    · exact ⟨S.m.vertex hzu,hzw,fun hs => hz (singleton_subset_iff.mp hs)⟩
    · obtain ⟨i,hi',rfl⟩ := mem_image.mp hC
      exact ⟨(pairs i hi').1,(pairs i hi').2,fun hs => hz (hs (by simp))⟩)
  rw [card_insert_of_notMem hn,hi] at hh
  have := S.slack
  omega

lemma partner (ha : A ∈ S.D) (hc : A.card = r+1) (hz : z ∈ S.cl A) (hn : z ∉ A)
    (hb : B.card = r) (hba : B ⊆ A) : ∃ i ∈ B, i ∈ S.adj z := by
  by_contra! bad
  have ag := S.act ha
  have gu := S.m.ground _ ag
  refine S.star ha hc gu (.inr ag) Subset.rfl hn (gu hz)
    (S.m.least ag (singleton_subset_iff.mpr hz)) hb hba ?_
  intro i hi
  have hz' : i ≠ z := by intro he; exact hn (he ▸ hba hi)
  have hi' := S.sub ha (hba hi)
  have hp : ({z,i} : Pt) ∈ S.D := by
    by_contra h
    exact bad i hi (mem_filter.mpr ⟨hi',hz',h⟩)
  exact ⟨hp,S.m.least ag (insert_subset hz (singleton_subset_iff.mpr (S.m.ext (S.sub ha) (hba hi))))⟩

lemma clash (hb : B.card = r) (hx : x ∉ B) (hy : y ∉ B)
    (ha : insert x B ∈ S.D) (hc : insert y B ∈ S.D)
    (hw : W.card ≤ r+1+v) (hu : W ⊆ S.U)
    (h1 : S.cl (insert x B) ⊆ W) (h2 : S.cl (insert y B) ⊆ W) : x = y := by
  by_contra he
  have gy := S.act hc
  have sy := S.m.ext (S.sub hc)
  have yb : y ∈ insert y B := mem_insert_self _ _
  refine S.star ha (by rw [card_insert_of_notMem hx,hb]) hu (.inl hw) h1
    (by simp [Ne.symm he,hy]) (S.sub hc yb)
    ((S.m.least gy (singleton_subset_iff.mpr (sy yb))).trans h2)
    hb (subset_insert _ _) ?_
  intro i hi
  have sub : ({y,i} : Pt) ⊆ insert y B := by grind
  exact ⟨S.m.lower sub hc,(S.m.least gy (sub.trans sy)).trans h2⟩


lemma fan {X T : Pt} (hb : B.card = r) (ht : v+1 < T.card)
    (hh : ∀ x ∈ T, x ∉ B ∧ insert x B ∈ S.D ∧ S.cl (insert x B) ⊆ insert x B ∪ X)
    (sz : X.card ≤ v) :
    X.card = v ∧ ∃ x ∈ T, X ⊆ S.cl (insert x B) := by
  have unique : ∀ Y : Pt, Y.card < v →
      (T.filter fun i => S.cl (insert i B) ⊆ insert i B ∪ Y).card ≤ 1 := by
    intro Y hy
    apply card_le_one.mpr
    intro x hx y hy'
    obtain ⟨tx,cx⟩ := mem_filter.mp hx
    obtain ⟨ty,cy⟩ := mem_filter.mp hy'
    obtain ⟨nx,ax,_⟩ := hh x tx
    obtain ⟨ny,ay,_⟩ := hh y ty
    let W := insert x (insert y B) ∪ Y
    have hw : W.card ≤ r+1+v := by
      have h := card_union_le (insert x (insert y B)) Y
      have := card_insert_le x (insert y B)
      have := card_insert_le y B
      unfold W
      omega
    apply S.clash hb nx ny ax ay (W := W ∩ S.U)
      ((card_le_card inter_subset_left).trans hw) inter_subset_right
    · exact subset_inter (cx.trans (by unfold W; grind)) (S.m.ground _ (S.act ax))
    · exact subset_inter (cy.trans (by unfold W; grind)) (S.m.ground _ (S.act ay))
  have eq : X.card = v := by
    by_contra hne
    have h := unique X (by omega)
    rw [filter_true_of_mem (fun x hx => (hh x hx).2.2)] at h
    omega
  refine ⟨eq,?_⟩
  by_contra! bad
  let f := fun z => T.filter (fun i => S.cl (insert i B) ⊆ insert i B ∪ X.erase z)
  have sub : T ⊆ X.biUnion f := by
    intro i hi
    obtain ⟨z,hz,hn⟩ := not_subset.mp (bad i hi)
    have hh' := (hh i hi).2.2
    exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hi,by grind⟩⟩
  have le := (card_le_card sub).trans (card_biUnion_le)
  have h : ∑ z ∈ X, (f z).card ≤ ∑ _z ∈ X, 1 := sum_le_sum fun z hz =>
    unique (X.erase z) (by have := card_erase_lt_of_mem hz; omega)
  simp at h
  omega

noncomputable def halo (B Z : Pt) := Z.filter fun z => ∃ i ∈ B, i ∈ S.adj z

lemma outside (ha : A ∈ S.D) (hc : A.card = r+1)
    (hb : B.card = r) (sub : B ⊆ A) {Z : Pt} (h : S.cl A ⊆ A ∪ Z) :
    S.cl A ⊆ A ∪ S.halo B Z := by
  intro z hz
  rcases mem_union.mp (h hz) with hin|out
  · exact mem_union_left _ hin
  · by_cases hin : z ∈ A
    · exact mem_union_left _ hin
    exact mem_union_right _ (mem_filter.mpr ⟨out,S.partner ha hc hz hin hb sub⟩)

end Scene
end Panurge
