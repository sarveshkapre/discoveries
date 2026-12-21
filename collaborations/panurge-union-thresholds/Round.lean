import Holes
open Finset
namespace Panurge.Scene
variable {r u v : ℕ} (S : Scene r u v) {R X B : Pt}

noncomputable def link (R : Pt) := R.filter fun y => ∃ x ∈ S.U \ R, ({x,y} : Pt) ∈ S.D
noncomputable def ends (R : Pt) := (S.holes R 2).biUnion id

lemma support {A : Pt} (ha : A ∈ S.extra R) :
    A ∩ R ⊆ S.link R ∧ (A ∩ R).card ≤ r := by
  obtain ⟨h,no⟩ := mem_filter.mp ha
  obtain ⟨x,hx,hn⟩ := not_subset.mp no
  constructor
  · intro i hi
    obtain ⟨ia,ir⟩ := mem_inter.mp hi
    exact mem_filter.mpr ⟨ir,x,mem_sdiff.mpr ⟨S.sub h hx,hn⟩,S.m.lower (by grind) h⟩
  · have e := S.rank A h
    have hh := card_lt_card (show A ∩ R ⊂ A from ⟨inter_subset_left,by grind⟩)
    omega

lemma extra_le (R : Pt) : (S.extra R).card ≤ 2^(S.U \ R).card * H (S.link R).card r := by
  let I := (S.U \ R).powerset ×ˢ ((S.link R).powerset.filter fun A => A.card ≤ r)
  let f := fun p : Pt × Pt => p.1 ∪ p.2
  have h : S.extra R ⊆ I.image f := by
    intro A ha
    obtain ⟨h1,h2⟩ := S.support ha
    have hs := S.sub (mem_filter.mp ha).1
    exact mem_image.mpr ⟨(A \ R,A ∩ R),mem_product.mpr
      ⟨mem_powerset.mpr (by simp only; grind),mem_filter.mpr ⟨mem_powerset.mpr h1,h2⟩⟩,
      by simp only [f]; ext; grind⟩
  have g := (card_le_card h).trans card_image_le
  unfold I at g
  rwa [card_product,card_powerset,small_count] at g

lemma ends_le (R : Pt) : (S.ends R).card ≤ (S.holes R 2).card * 2 :=
  card_biUnion_le.trans (simple_sum fun _ h => (mem_powersetCard.mp (mem_sdiff.mp h).1).2.le)

lemma full_cost {A : Pt} (ha : A ∈ S.D) (hc : A.card = r+1)
    (ar : A ⊆ R) (hr : R.card = S.k+(r+1)) (xx : S.U \ R ⊆ S.cl A)
    (hb : B.card = r) (ba : B ⊆ A) (h : B ⊆ S.link R ∨ S.link R ⊆ B) : False := by
  have ag := S.act ha
  have sg := S.m.ground _ ag
  have ext := S.m.ext (S.sub ha)
  rcases h with h|h
  · have hp : ∀ i ∈ B, ∃ x ∈ S.U \ R, ({x,i} : Pt) ∈ S.D :=
      fun i hi => (mem_filter.mp (h hi)).2
    choose! f hf hf' using hp
    have nn : ∀ i ∈ B, f i ∉ R := fun i hi => (mem_sdiff.mp (hf i hi)).2
    let I := B.image fun i => ({f i,i} : Pt)
    have ci : I.card = r := by
      have inj : Set.InjOn (fun i => ({f i,i} : Pt)) ↑B := by
        intro i hi j hj eq
        have ri := ar (ba hi)
        have nj := nn j hj
        dsimp at eq
        have : i ∈ ({f j,j} : Pt) := by rw [← eq]; simp
        grind
      exact (card_image_of_injOn inj).trans hb
    have nz : (S.U \ R).Nonempty := by
      have hi : 0 < B.card := by have := S.positive; have := S.small; have := S.slack; omega
      obtain ⟨i,hi⟩ := card_pos.mp hi
      exact ⟨_,hf i hi⟩
    obtain ⟨z,hz⟩ := nz
    have no : ({z} : Pt) ∉ I := by
      intro hi
      obtain ⟨i,hi,eq⟩ := mem_image.mp hi
      have ze : i ∈ ({z} : Pt) := by rw [← eq]; simp
      exact (mem_sdiff.mp hz).2 (mem_singleton.mp ze ▸ ar (ba hi))
    have b := S.excess ha hc sg (.inr ag) Subset.rfl (E := insert {z} I) (by
      intro C hc
      rcases mem_insert.mp hc with rfl|hI
      · exact ⟨S.m.vertex (mem_sdiff.mp hz).1,S.m.least ag (singleton_subset_iff.mpr (xx hz)),
          fun hs => (mem_sdiff.mp hz).2 (ar (singleton_subset_iff.mp hs))⟩
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hI
        exact ⟨hf' i hi,S.m.least ag (insert_subset (xx (hf i hi)) (singleton_subset_iff.mpr (ext (ba hi)))),
          fun hs => nn i hi (ar (hs (by simp)))⟩)
    rw [card_insert_of_notMem no,ci] at b
    have := S.slack
    omega
  · have b := S.excess ha hc sg (.inr ag) Subset.rfl (E := S.extra R) (by
      intro C hc
      obtain ⟨cd,cn⟩ := mem_filter.mp hc
      refine ⟨cd,S.m.least ag ?_,fun hs => cn (hs.trans ar)⟩
      intro z hz
      by_cases zr : z ∈ R
      · exact ext (ba (h ((S.support hc).1 (mem_inter.mpr ⟨hz,zr⟩))))
      · exact xx (mem_sdiff.mpr ⟨S.sub cd hz,zr⟩))
    have := S.defect hr
    omega

lemma scarce (hr : R.card = S.k+(r+1)) (ru : R ⊆ S.U) (hb : B.card = r) (br : B ⊆ R)
    (clean : Disjoint B (S.ends R)) (h : B ⊆ S.link R ∨ S.link R ⊆ B) :
    R.card ≤ r + (v+1) + (extBad (S.holes R (r+1)) R B).card := by
  let T := (R \ B).filter fun x => insert x B ∈ S.D
  have g : ∀ x ∈ T, x ∉ B ∧ insert x B ∈ S.D ∧ S.cl (insert x B) ⊆ insert x B ∪ (S.U \ R) := by
    intro x hx
    obtain ⟨h1,ha⟩ := mem_filter.mp hx
    obtain ⟨xr,xb⟩ := mem_sdiff.mp h1
    refine ⟨xb,ha,?_⟩
    intro z hz
    by_cases hin : z ∈ insert x B
    · exact mem_union_left _ hin
    refine mem_union_right _ (mem_sdiff.mpr ⟨S.m.ground _ (S.act ha) hz,?_⟩)
    intro zr
    obtain ⟨i,hi,had⟩ := S.partner ha (by rw [card_insert_of_notMem xb,hb]) hz hin hb (subset_insert _ _)
    obtain ⟨_,ne,no⟩ := mem_filter.mp had
    have ir := br hi
    have he : ({z,i} : Pt) ∈ S.holes R 2 :=
      mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨by grind,by simp [Ne.symm ne]⟩,no⟩
    exact disjoint_left.mp clean hi (mem_biUnion.mpr ⟨_,he,by simp⟩)
  have le : T.card ≤ v+1 := by
    by_contra! ht
    have size : (S.U \ R).card ≤ v := by
      rw [card_sdiff_of_subset ru,hr]; have := S.room; unfold U; omega
    obtain ⟨_,x,hx,xx⟩ := S.fan hb ht g size
    obtain ⟨xb,ha,_⟩ := g x hx
    have xr := (mem_sdiff.mp (mem_filter.mp hx).1).1
    exact S.full_cost ha (by rw [card_insert_of_notMem xb,hb]) (insert_subset xr br)
      hr xx hb (subset_insert _ _) h
  have sub : R \ B ⊆ T ∪ extBad (S.holes R (r+1)) R B := by
    intro x hx
    obtain ⟨xr,xb⟩ := mem_sdiff.mp hx
    by_cases hd : insert x B ∈ S.D
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hd⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨xr,xb,mem_sdiff.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset xr br,by rw [card_insert_of_notMem xb,hb]⟩,hd⟩⟩)
  have g' := (card_le_card sub).trans (card_union_le _ _)
  rw [card_sdiff_of_subset br,hb] at g'
  omega
end Panurge.Scene
