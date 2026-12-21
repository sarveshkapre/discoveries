module

public import Mathlib

@[expose] public section

/- Six -/
/-!
# The sharp six-set upper bound after compression
The hypotheses are the properties of the representative-column and
minimum-generator construction proved in Section 2 of the draft.
-/
open Finset
namespace Panurge

abbrev Row := Finset ℕ

structure System (k : ℕ) where
  U : Row
  D : Finset Row
  cl : Row → Row
  empty : ∅ ∈ D
  bot : cl ∅ = ∅
  vertex : ∀ i ∈ U, {i} ∈ D
  lower : ∀ {A B}, A ⊆ B → B ∈ D → A ∈ D
  ext : ∀ {A}, A ∈ D → A ⊆ cl A
  ground : ∀ {A}, A ∈ D → cl A ⊆ U
  mono : ∀ {A B}, B ∈ D → A ⊆ cl B → cl A ⊆ cl B
  price : ∀ W ⊆ U, (W.card + k ≤ U.card ∨ ∃ A ∈ D, W = cl A) →
    (D.filter fun B => cl B ⊆ W).card + (U.card - (k + W.card)) ≤ 5

variable {k : ℕ} (S : System k) {A B W : Row}
namespace System

def miss := S.U.powersetCard 2 \ S.D

lemma sub (ha : A ∈ S.D) : A ⊆ S.U := (S.ext ha).trans (S.ground ha)

lemma capped (ha : A ∈ S.D) : (S.D.filter fun B => S.cl B ⊆ S.cl A).card ≤ 5 := by
  have := S.price _ (S.ground ha) (.inr ⟨A,ha,rfl⟩)
  omega

lemma rank (ha : A ∈ S.D) : A.card ≤ 2 := by
  have h : A.powerset ⊆ S.D.filter fun B => S.cl B ⊆ S.cl A := by
    intro B hb
    have h := mem_powerset.mp hb
    exact mem_filter.mpr ⟨S.lower h ha,S.mono ha (h.trans (S.ext ha))⟩
  have hle := (card_le_card h).trans (S.capped ha)
  rw [card_powerset] at hle
  by_contra! hn
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 3 ≤ A.card)
  omega

lemma cost (hw : W ⊆ S.U)
    (hc : ∀ i ∈ W, S.cl {i} ⊆ W) {E : Finset Row}
    (he : ∀ T ∈ E, T ∈ S.D ∧ S.cl T ⊆ W ∧ T.card = 2) :
    1 + W.card + E.card ≤ (S.D.filter fun B => S.cl B ⊆ W).card := by
  let I : Finset Row := W.image fun i => {i}
  have hI : I.card = W.card := by
    exact card_image_of_injective _ (fun _ _ h => singleton_inj.mp h)
  have size : ∀ T ∈ I, T.card = 1 := by
    intro T ht
    obtain ⟨i,_,rfl⟩ := mem_image.mp ht
    exact card_singleton _
  have h0 : (∅ : Row) ∉ I := by intro hh; simpa using size _ hh
  have hd : Disjoint (insert ∅ I) E := by
    rw [disjoint_left]
    intro T ht he'
    have ht2 := (he _ he').2.2
    rcases mem_insert.mp ht with rfl|hi
    · simp at ht2
    · have := size T hi
      omega
  have hsub : insert ∅ I ∪ E ⊆ S.D.filter fun B => S.cl B ⊆ W := by
    intro T ht
    apply mem_filter.mpr
    rcases mem_union.mp ht with h|h
    · rcases mem_insert.mp h with rfl|hi
      · exact ⟨S.empty, by rw [S.bot]; exact empty_subset _⟩
      · obtain ⟨i,hi',rfl⟩ := mem_image.mp hi
        exact ⟨S.vertex i (hw hi'), hc i hi'⟩
    · exact ⟨(he _ h).1,(he _ h).2.1⟩
  have h := card_le_card hsub
  rw [card_union_of_disjoint hd, card_insert_of_notMem h0, hI] at h
  omega

lemma size_bound : S.U.card ≤ k + 4 := by
  have h := S.price _ (S.ground S.empty) (.inr ⟨_,S.empty,rfl⟩)
  have h1 : 0 < (S.D.filter fun B => S.cl B ⊆ S.cl ∅).card :=
    card_pos.mpr ⟨∅,mem_filter.mpr ⟨S.empty,Subset.rfl⟩⟩
  rw [S.bot] at h h1
  rw [card_empty] at h
  omega

lemma pair_bound (ha : A ∈ S.D) (h2 : A.card = 2) : S.U.card ≤ k + 3 := by
  have h := S.cost (E := {A}) (S.ground ha)
    (fun i hi => S.mono ha (singleton_subset_iff.mpr hi)) (by simpa using And.intro ha h2)
  rw [card_singleton] at h
  have := S.price _ (S.ground ha) (.inr ⟨A,ha,rfl⟩)
  omega

lemma clash (hw : W ⊆ S.U) (hw3 : 3 ≤ W.card)
    (hc : ∀ i ∈ W, S.cl {i} ⊆ W)
    (ha : A ∈ S.D) (hb : B ∈ S.D) (ha2 : A.card = 2) (hb2 : B.card = 2)
    (ha' : S.cl A ⊆ W) (hb' : S.cl B ⊆ W) (hab : A ≠ B) :
    5 < (S.D.filter fun C => S.cl C ⊆ W).card := by
  have h := S.cost (E := {A,B}) hw hc (by
    intro T ht
    simp only [mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact ⟨ha,ha',ha2⟩
    · exact ⟨hb,hb',hb2⟩)
  rw [card_eq_two.mpr ⟨_,_,hab,rfl⟩] at h
  omega

lemma rigid (ha : A ∈ S.D) (h2 : A.card = 2)
    (hb : B ∈ S.D) (hb2 : B.card = 2) (hsub : B ⊆ S.cl A) : B = A := by
  by_contra h
  have h3 : 3 ≤ (S.cl A).card := by
    by_contra! hh
    exact h ((eq_of_subset_of_card_le hsub (by omega)).trans
      (eq_of_subset_of_card_le (S.ext ha) (by omega)).symm)
  exact (S.capped ha).not_gt (S.clash (S.ground ha) h3
    (fun i hi => S.mono ha (singleton_subset_iff.mpr hi))
    hb ha hb2 h2 (S.mono ha hsub) Subset.rfl h)

lemma closed_cross {P Q : Row} 
    (hd : Disjoint P Q) (hu : P ∪ Q = S.U)
    (h : ∀ i ∈ P, ∀ j ∈ Q, ({i,j} : Row) ∈ S.D)
    {i j : ℕ} (hi : i ∈ P) (hj : j ∈ Q) :
    S.cl {i,j} = {i,j} := by
  have ha := h i hi j hj
  have hij : i ≠ j := fun e => disjoint_left.mp hd hi (e.symm ▸ hj)
  have he : ({i,j} : Row).card = 2 := card_eq_two.mpr ⟨_,_,hij,rfl⟩
  apply Subset.antisymm _ (S.ext ha)
  intro z hz
  by_contra hn
  have hzU := S.ground ha hz
  rw [← hu] at hzU
  have sub := S.ext ha
  rcases mem_union.mp hzU with hzp|hzq
  · have hne : z ≠ j := by grind
    have := S.rigid ha he (h z hzp j hj) (card_eq_two.mpr ⟨_,_,hne,rfl⟩) (by grind)
    grind
  · have hne : i ≠ z := by grind
    have := S.rigid ha he (h i hi z hzq) (card_eq_two.mpr ⟨_,_,hne,rfl⟩) (by grind)
    grind

lemma side {P Q : Row} (hd : Disjoint P Q) (hu : P ∪ Q = S.U)
    (h : ∀ i ∈ P, ∀ j ∈ Q, ({i,j} : Row) ∈ S.D)
    (hn : S.U.card = k+3) (hp : P.Nonempty) : Q.card ≤ 1 := by
  obtain ⟨i,hi⟩ := hp
  apply card_le_one.mpr
  intro j hj z hz
  by_contra hne
  have hij : i ≠ j := fun e => disjoint_left.mp hd hi (e.symm ▸ hj)
  have hiz : i ≠ z := fun e => disjoint_left.mp hd hi (e.symm ▸ hz)
  have ha := S.closed_cross hd hu h hi hj
  have hb := S.closed_cross hd hu h hi hz
  let W : Row := {i,j,z}
  have hW : W ⊆ S.U := by rw [← hu]; unfold W; grind
  have h3 : W.card = 3 := by simp [W,hij,hiz,hne]
  have hc : ∀ a ∈ W, S.cl {a} ⊆ W := by
    intro a hmem
    unfold W at *
    by_cases hx : a = z
    · exact (S.mono (h i hi z hz) (by rw [hb]; grind)).trans (by rw [hb]; grind)
    · exact (S.mono (h i hi j hj) (by rw [ha]; grind)).trans (by rw [ha]; grind)
  have hf := S.clash hW h3.ge hc (h i hi j hj) (h i hi z hz)
    (by simp [hij]) (by simp [hiz]) (by rw [ha]; unfold W; grind)
    (by rw [hb]; unfold W; grind) (by
      intro e
      have hj' : j ∈ ({i,z} : Row) := by rw [← e]; simp
      simp [Ne.symm hij,hne] at hj')
  have := S.price W hW (.inl (by omega))
  omega

lemma cross (hn : S.U.card = k+3) (hp : W ⊆ S.U) (hw : W.Nonempty)
    (hl : W.card < S.U.card) : ∃ i ∈ W, ∃ j ∈ S.U \ W, ({i,j} : Row) ∈ S.miss := by
  have hu : W ∪ (S.U \ W) = S.U := union_sdiff_of_subset hp
  have hd : Disjoint W (S.U \ W) := disjoint_sdiff_self_right
  have hq : (S.U \ W).Nonempty := by
    rw [← card_pos,card_sdiff_of_subset hp]; omega
  by_contra! hm
  have h : ∀ i ∈ W, ∀ j ∈ S.U \ W, ({i,j} : Row) ∈ S.D := by
    intro i hi j hj
    by_contra hn'
    have hij : i ≠ j := fun e => disjoint_left.mp hd hi (e.symm ▸ hj)
    exact hm i hi j hj (mem_sdiff.mpr ⟨mem_powersetCard.mpr
      ⟨by have := hp hi; have := (mem_sdiff.mp hj).1; grind, by simp [hij]⟩,hn'⟩)
  have h1 := S.side hd hu h hn hw
  have h2 := S.side hd.symm ((union_comm _ _).trans hu)
    (fun j hj i hi => by rw [pair_comm]; exact h i hi j hj) hn hq
  rw [card_sdiff_of_subset hp] at h1
  omega

lemma grow (hn : S.U.card = k+3) (m : ℕ) (hm : m < S.U.card) :
    ∃ P ⊆ S.U, P.card = m+1 ∧ m ≤ (S.miss.filter fun A => A ⊆ P).card := by
  induction m with
  | zero =>
    obtain ⟨i,hi⟩ := card_pos.mp hm
    exact ⟨{i}, singleton_subset_iff.mpr hi,card_singleton _,Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨P,hp,hc,hf⟩ := ih (by omega)
    obtain ⟨i,hi,j,hj,he⟩ := S.cross hn hp (card_pos.mp (by omega)) (by omega)
    obtain ⟨hj',hj''⟩ := mem_sdiff.mp hj
    refine ⟨insert j P,insert_subset hj' hp,by rw [card_insert_of_notMem hj'']; omega,?_⟩
    let F := S.miss.filter fun A => A ⊆ P
    have hnot : ({i,j} : Row) ∉ F := by
      intro h
      exact hj'' ((mem_filter.mp h).2 (by simp))
    have hsub : insert ({i,j} : Row) F ⊆ S.miss.filter fun A => A ⊆ insert j P := by
      intro A ha
      rcases mem_insert.mp ha with rfl|ha'
      · exact mem_filter.mpr ⟨he,by grind⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp ha').1,
          (mem_filter.mp ha').2.trans (subset_insert _ _)⟩
    have hh := card_le_card hsub
    rw [card_insert_of_notMem hnot] at hh
    exact (Nat.succ_le_succ hf).trans hh

lemma count : S.D.card + S.miss.card ≤ 1 + S.U.card + S.U.card.choose 2 := by
  let I : Finset Row := S.U.image fun i => {i}
  have hd : Disjoint S.D S.miss := disjoint_sdiff_self_right
  have h : S.D ∪ S.miss ⊆ insert ∅ I ∪ S.U.powersetCard 2 := by
    intro A ha
    rcases mem_union.mp ha with hh | hh
    · have h2 := S.rank hh
      have hsub := S.sub hh
      rcases Nat.lt_or_eq_of_le h2 with hlt|he
      · apply mem_union_left
        by_cases h0 : A.card = 0
        · rw [card_eq_zero.mp h0]; simp
        obtain ⟨a,rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
        exact mem_insert_of_mem (mem_image.mpr ⟨a,singleton_subset_iff.mp hsub,rfl⟩)
      · exact mem_union_right _ (mem_powersetCard.mpr ⟨hsub,he⟩)
    · exact mem_union_right _ (mem_sdiff.mp hh).1
  have hl := (card_le_card h).trans (card_union_le _ _)
  rw [card_union_of_disjoint hd,card_powersetCard] at hl
  have := card_insert_le (∅ : Row) I
  have hi : I.card ≤ S.U.card := card_image_le
  omega

theorem six_upper : S.D.card ≤ 1 + (k+2) + (k+2).choose 2 + 1 := by
  have hcnt := S.count
  by_cases hn : S.U.card ≤ k+2
  · have := Nat.choose_le_choose 2 hn
    omega
  by_cases he : S.U.card = k+3
  · obtain ⟨P,_,_,hf⟩ := S.grow he (k+2) (by omega)
    have hm := hf.trans (card_filter_le _ _)
    rw [he,Nat.choose_succ_succ (k+2) 1,Nat.choose_one_right,show Nat.succ 1 = 2 from rfl] at hcnt
    omega
  let I : Finset Row := S.U.image fun i => {i}
  have h : S.D ⊆ insert ∅ I := by
    intro A ha
    have := S.rank ha
    have := S.pair_bound ha
    by_cases h0 : A.card = 0
    · rw [card_eq_zero.mp h0]; simp
    obtain ⟨a,rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
    exact mem_insert_of_mem (mem_image.mpr ⟨a,singleton_subset_iff.mp (S.sub ha),rfl⟩)
  have hl := (card_le_card h).trans (card_insert_le _ _)
  have hi : I.card ≤ S.U.card := card_image_le
  have := S.size_bound
  have h1 := Nat.choose_le_choose 2 (show 2 ≤ k+2 by omega)
  rw [Nat.choose_self] at h1
  omega

end System
end Panurge


/- Columns -/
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


/- Closure -/
open Finset
namespace Panurge.Model
variable {k t : ℕ} (M : Model k t) {A B W : Finset ℕ} {x y : ℕ}

def cl (A : Finset ℕ) := M.U.filter (fun i => ∀ B ∈ M.G, A ⊆ B → i ∈ B)

lemma ext (h : A ⊆ M.U) : A ⊆ M.cl A := fun _ hi =>
  mem_filter.mpr ⟨h hi,fun _ _ hs => hs hi⟩

lemma least (hb : B ∈ M.G) (h : A ⊆ B) : M.cl A ⊆ B :=
  fun _ hi => (mem_filter.mp hi).2 B hb h

lemma fixed (ha : A ∈ M.G) : M.cl A = A :=
  Subset.antisymm (M.least ha Subset.rfl) (M.ext (M.ground _ ha))

lemma actual (hb : B ∈ M.G) (h : A ⊆ B) : M.cl A ∈ M.G := by
  obtain ⟨C,hc,hm⟩ := exists_min_image (M.G.filter (A ⊆ ·)) card
    ⟨B,mem_filter.mpr ⟨hb,h⟩⟩
  obtain ⟨hC,hAC⟩ := mem_filter.mp hc
  have e : M.cl A = C := by
    refine Subset.antisymm (M.least hC hAC) ?_
    intro i hi
    refine mem_filter.mpr ⟨M.ground _ hC hi,?_⟩
    intro D hd had
    have hle := hm (C ∩ D) (mem_filter.mpr ⟨M.meet _ hC _ hd,subset_inter hAC had⟩)
    have eq : C ∩ D = C := eq_of_subset_of_card_le inter_subset_left hle
    exact (mem_inter.mp (show i ∈ C ∩ D by rw [eq]; exact hi)).2
  rwa [e]

lemma point (hx : x ∈ M.U) : M.cl {x} ∈ M.G := by
  obtain ⟨B,hb,hxB⟩ := M.live x hx
  exact M.actual hb (singleton_subset_iff.mpr hxB)

lemma self (hx : x ∈ M.U) : x ∈ M.cl {x} :=
  M.ext (singleton_subset_iff.mpr hx) (mem_singleton_self _)

lemma unique (hx : x ∈ M.U) (hy : y ∈ M.U) (e : M.cl {x} = M.cl {y}) : x = y := by
  apply M.sep _ hx _ hy
  intro A ha
  constructor
  · intro ix
    exact M.least ha (singleton_subset_iff.mpr ix) (e.symm ▸ M.self hy : y ∈ M.cl {x})
  · intro iy
    exact M.least ha (singleton_subset_iff.mpr iy) (e ▸ M.self hx : x ∈ M.cl {y})

lemma step (hw : W ⊆ M.U) (hl : W.card < M.U.card) :
    ∃ x ∈ M.U, x ∉ W ∧ M.cl {x} ⊆ insert x W := by
  obtain ⟨x,hx,hm⟩ := exists_min_image (M.U \ W) (fun i => (M.cl {i}).card)
    (card_pos.mp (by rw [card_sdiff_of_subset hw]; omega))
  obtain ⟨xu,xw⟩ := mem_sdiff.mp hx
  refine ⟨x,xu,xw,?_⟩
  intro y hy
  by_cases hyw : y ∈ W
  · exact mem_insert_of_mem hyw
  have yu := M.ground _ (M.point xu) hy
  have h := hm y (mem_sdiff.mpr ⟨yu,hyw⟩)
  have e := eq_of_subset_of_card_le (M.least (M.point xu) (singleton_subset_iff.mpr hy)) h
  exact mem_insert.mpr (.inl (M.unique yu xu e))

lemma price {W : Finset ℕ} (hw : W ⊆ M.U) (good : W.card + k ≤ M.U.card ∨ W ∈ M.G) :
    (M.G.filter (· ⊆ W)).card + (M.U.card - (k + W.card)) ≤ t := by
  by_cases h : k + W.card < M.U.card
  · obtain ⟨x,hx,hnot,hs⟩ := M.step hw (by omega)
    have hc := card_insert_of_notMem hnot
    have hnew := price (W := insert x W) (insert_subset hx hw) (.inl (by omega))
    have sub : insert (M.cl {x}) (M.G.filter (· ⊆ W)) ⊆ M.G.filter (· ⊆ insert x W) := by
      intro A ha
      rcases mem_insert.mp ha with rfl|ha'
      · exact mem_filter.mpr ⟨M.point hx,hs⟩
      · exact mem_filter.mpr ⟨(mem_filter.mp ha').1, (mem_filter.mp ha').2.trans (subset_insert _ _)⟩
    have hn : M.cl {x} ∉ M.G.filter (· ⊆ W) := fun hmem =>
      hnot ((mem_filter.mp hmem).2 (M.self hx))
    have hl := card_le_card sub
    rw [card_insert_of_notMem hn] at hl
    omega
  · have := M.cap _ hw good
    omega
termination_by M.U.card - W.card
decreasing_by omega
end Panurge.Model


/- Generators -/
open Finset
namespace Panurge.Model
variable {k t : ℕ} (M : Model k t) {A B W : Finset ℕ}

def bits (A : Finset ℕ) := ∑ i ∈ A, 2^i
def cost (A : Finset ℕ) := A.card * (bits M.U + 1) + bits A

lemma size_order (ha : A ⊆ M.U) (h : A.card < B.card) : M.cost A < M.cost B := by
  have e : bits A ≤ bits M.U := sum_le_sum_of_subset_of_nonneg ha (by intros; exact Nat.zero_le _)
  have hh := Nat.mul_le_mul_right (bits M.U + 1) h
  rw [Nat.succ_mul] at hh
  unfold cost
  omega

lemma cost_inj (ha : A ⊆ M.U) (hb : B ⊆ M.U) (h : M.cost A = M.cost B) : A = B := by
  have e : A.card = B.card := by
    rcases lt_trichotomy A.card B.card with hl|he|hr
    · exact False.elim ((M.size_order ha hl).ne h)
    · exact he
    · exact False.elim ((M.size_order hb hr).ne h.symm)
  unfold cost at h
  rw [e] at h
  exact geomSum_injective (le_refl 2) (Nat.add_left_cancel h)

lemma costs (A B : Finset ℕ) :
    M.cost (A ∪ B) + M.cost (A ∩ B) = M.cost A + M.cost B := by
  have h := congrArg (fun n => n * (bits M.U + 1)) (card_union_add_card_inter A B)
  simp only [Nat.add_mul] at h
  have h' : bits (A ∪ B) + bits (A ∩ B) = bits A + bits B :=
    by unfold bits; exact sum_union_inter
  unfold cost
  omega

noncomputable def D : Family := by
  classical
  exact M.U.powerset.filter fun A => M.cl A ∈ M.G ∧
    ∀ B ⊆ M.U, M.cl B = M.cl A → M.cost A ≤ M.cost B

lemma gen : A ∈ M.D ↔ A ⊆ M.U ∧ M.cl A ∈ M.G ∧
    ∀ B ⊆ M.U, M.cl B = M.cl A → M.cost A ≤ M.cost B := by
  classical
  simp only [D,mem_filter,mem_powerset]

lemma injective : Set.InjOn M.cl ↑M.D := by
  intro A ha B hb he
  obtain ⟨a,_,p⟩ := M.gen.mp ha
  obtain ⟨b,_,q⟩ := M.gen.mp hb
  exact M.cost_inj a b (le_antisymm (p B b he.symm) (q A a he))

lemma onto : M.D.image M.cl = M.G := by
  classical
  ext A
  constructor
  · intro ha
    obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
    exact (M.gen.mp hb).2.1
  · intro ha
    obtain ⟨B,hb,hm⟩ := exists_min_image (M.U.powerset.filter (fun C => M.cl C = A)) M.cost
      ⟨A,mem_filter.mpr ⟨mem_powerset.mpr (M.ground _ ha),M.fixed ha⟩⟩
    obtain ⟨hB,e⟩ := mem_filter.mp hb
    exact mem_image.mpr ⟨B,M.gen.mpr ⟨mem_powerset.mp hB,e.symm ▸ ha,
      fun C hc eq => hm C (mem_filter.mpr ⟨mem_powerset.mpr hc,eq.trans e⟩)⟩,e⟩

lemma card_eq : M.D.card = M.G.card :=
  (card_image_of_injOn M.injective).symm.trans (congrArg card M.onto)

lemma bot : ∅ ∈ M.D := by
  refine M.gen.mpr ⟨empty_subset _,by rw [M.fixed M.empty]; exact M.empty,?_⟩
  simp [cost,bits]

lemma vertex {x : ℕ} (hx : x ∈ M.U) : {x} ∈ M.D := by
  refine M.gen.mpr ⟨singleton_subset_iff.mpr hx,M.point hx,?_⟩
  intro B hb e
  by_cases h : 1 < B.card
  · exact (M.size_order (singleton_subset_iff.mpr hx) (by simpa using h : ({x} : Finset ℕ).card < B.card)).le
  have ne : 0 < B.card := by
    by_contra! he
    rw [card_eq_zero.mp (by omega : B.card = 0),M.fixed M.empty] at e
    have hx' := M.self hx
    rw [← e] at hx'
    simp at hx'
  obtain ⟨y,rfl⟩ := card_eq_one.mp (show B.card = 1 by omega)
  rw [M.unique (singleton_subset_iff.mp hb) hx e]

lemma lower (h : A ⊆ B) (hb : B ∈ M.D) : A ∈ M.D := by
  obtain ⟨bu,bg,bmin⟩ := M.gen.mp hb
  have sub := h.trans (M.ext bu)
  refine M.gen.mpr ⟨h.trans bu,M.actual bg sub,?_⟩
  intro C cu e
  let R := B \ A
  have ru : R ⊆ M.U := sdiff_subset.trans bu
  have uu := union_subset cu ru
  have rb : R ⊆ M.cl B := sdiff_subset.trans (M.ext bu)
  have cb : C ⊆ M.cl B := (M.ext cu).trans (by rw [e]; exact M.least bg sub)
  have cg := M.actual bg (union_subset cb rb)
  have ac : A ⊆ M.cl (C ∪ R) := by
    apply (M.ext (h.trans bu)).trans
    rw [← e]
    exact M.least cg (subset_union_left.trans (M.ext uu))
  have eq : M.cl (C ∪ R) = M.cl B := by
    apply Subset.antisymm (M.least bg (union_subset cb rb))
    apply M.least cg
    have rc : R ⊆ M.cl (C ∪ R) := subset_union_right.trans (M.ext uu)
    exact (union_sdiff_of_subset h) ▸ union_subset ac rc
  have m := bmin _ uu eq
  have p := M.costs A R
  have q := M.costs C R
  have un : A ∪ R = B := union_sdiff_of_subset h
  have dis : A ∩ R = ∅ := disjoint_iff_inter_eq_empty.mp disjoint_sdiff_self_right
  rw [un,dis,show M.cost ∅ = 0 by simp [cost,bits]] at p
  omega

lemma count (W : Finset ℕ) :
    (M.D.filter fun B => M.cl B ⊆ W).card = (M.G.filter (· ⊆ W)).card := by
  classical
  have h : (M.D.filter fun B => M.cl B ⊆ W).image M.cl = M.G.filter (· ⊆ W) := by
    rw [← M.onto,filter_image]
  exact (card_image_of_injOn (M.injective.mono (show
    (↑(M.D.filter fun B => M.cl B ⊆ W) : Set (Finset ℕ)) ⊆ ↑M.D from
      fun _ ha => (mem_filter.mp ha).1))).symm.trans (congrArg card h)

end Panurge.Model


/- Sharp -/
open Finset
namespace Panurge
def H (n d : ℕ) := ∑ i ∈ range (d+1), n.choose i

def exampleSize (k t m : ℕ) := ∃ F : Family, Closed F ∧ F.card = m ∧
  (∀ A ∈ F, k ≤ A.card) ∧
  ∀ K : Finset ℕ, k ≤ K.card → (F.filter fun A => K ⊆ A).card ≤ t

lemma small_count (U : Finset ℕ) (d : ℕ) :
    (U.powerset.filter (fun A => A.card ≤ d)).card = H U.card d := by
  have e : U.powerset.filter (fun A => A.card ≤ d) =
      (range (d+1)).biUnion (fun i => U.powersetCard i) := by
    ext A
    simp only [mem_filter,mem_powerset,mem_biUnion,mem_range,mem_powersetCard]
    constructor
    · exact fun h => ⟨A.card, Nat.lt_succ_of_le h.2,h.1,rfl⟩
    · rintro ⟨i,hi,hs,rfl⟩
      exact ⟨hs,Nat.le_of_lt_succ hi⟩
  rw [e,card_biUnion]
  · simp [H]
  · intro i _ j _ h
    apply disjoint_left.mpr
    intro A hi hj
    exact h ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)

lemma boolean (k d : ℕ) : exampleSize k (2^d) (H (k+d) d) := by
  let U := range (k+d)
  let F := U.powerset.filter fun A => k ≤ A.card
  have m : ∀ A, A ∈ F ↔ A ⊆ U ∧ k ≤ A.card := fun A => by simp [F]
  have sz : U.card = k+d := card_range _
  refine ⟨F,?_,?_,fun A h => ((m A).mp h).2,?_⟩
  · intro A ha B hb
    obtain ⟨sa,la⟩ := (m A).mp ha
    exact (m _).mpr ⟨union_subset sa ((m B).mp hb).1,la.trans (card_le_card subset_union_left)⟩
  · have e : F.image (U \ ·) = U.powerset.filter (fun A => A.card ≤ d) := by
      ext A
      simp only [mem_image,mem_filter,mem_powerset,m]
      constructor
      · rintro ⟨B,⟨hb,lb⟩,rfl⟩
        exact ⟨sdiff_subset,by rw [card_sdiff_of_subset hb]; omega⟩
      · rintro ⟨ha,la⟩
        exact ⟨U \ A,⟨sdiff_subset,by rw [card_sdiff_of_subset ha]; omega⟩,
          Finset.sdiff_sdiff_eq_self ha⟩
    have inj : Set.InjOn (U \ ·) ↑F := by
      intro A ha B hb eq
      have h := congrArg (U \ ·) eq
      rwa [Finset.sdiff_sdiff_eq_self ((m A).mp ha).1,Finset.sdiff_sdiff_eq_self ((m B).mp hb).1] at h
    rw [← card_image_of_injOn inj,e,small_count,sz]
  · intro K hk
    by_cases sub : K ⊆ U
    · let S := F.filter (K ⊆ ·)
      have hin : S.image (· \ K) ⊆ (U \ K).powerset := by
        intro A ha
        obtain ⟨B,hb,rfl⟩ := mem_image.mp ha
        exact mem_powerset.mpr (sdiff_subset_sdiff (((m B).mp (mem_filter.mp hb).1).1) Subset.rfl)
      have inj : Set.InjOn (· \ K) ↑S := by
        intro A ha B hb eq
        have h := congrArg (· ∪ K) eq
        rwa [sdiff_union_of_subset (mem_filter.mp ha).2,sdiff_union_of_subset (mem_filter.mp hb).2] at h
      have h := card_le_card hin
      rw [card_image_of_injOn inj,card_powerset,card_sdiff_of_subset sub] at h
      exact h.trans (Nat.pow_le_pow_right (by decide) (by omega))
    · have e : F.filter (K ⊆ ·) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro A ha
        exact sub ((mem_filter.mp ha).2.trans ((m A).mp (mem_filter.mp ha).1).1)
      rw [e]; simp

lemma extend {k t m : ℕ} (h : exampleSize k t m) : exampleSize k (t+1) (m+1) := by
  obtain ⟨F,hf,hm,large,safe⟩ := h
  let U := F.biUnion id
  let V := U ∪ range (U.card+k+1)
  have sub : ∀ A ∈ F, A ⊆ V := by
    intro A ha i hi
    exact mem_union_left _ (mem_biUnion.mpr ⟨A,ha,hi⟩)
  have big : U.card+k+1 ≤ V.card :=
    (card_range _).symm.le.trans (card_le_card subset_union_right)
  have fresh : V ∉ F := by
    intro hv
    have h : V ⊆ U := fun _ hi => mem_biUnion.mpr ⟨V,hv,hi⟩
    have := card_le_card h
    omega
  refine ⟨insert V F,?_,by rw [card_insert_of_notMem fresh,hm],?_,?_⟩
  · intro A ha B hb
    rcases mem_insert.mp ha with rfl|ha'
    · have h : B ⊆ V := by rcases mem_insert.mp hb with rfl|h; exact Subset.rfl; exact sub _ h
      rw [union_eq_left.mpr h]; exact mem_insert_self _ _
    · rcases mem_insert.mp hb with rfl|hb'
      · rw [union_eq_right.mpr (sub _ ha')]; exact mem_insert_self _ _
      · exact mem_insert_of_mem (hf _ ha' _ hb')
  · intro A ha
    rcases mem_insert.mp ha with rfl|h
    · omega
    · exact large _ h
  · intro K hk
    have su : (insert V F).filter (K ⊆ ·) ⊆ insert V (F.filter (K ⊆ ·)) := by grind
    exact (card_le_card su).trans ((card_insert_le _ _).trans (Nat.succ_le_succ (safe K hk)))

theorem sharp (k d u : ℕ) : exampleSize k (2^d+u) (H (k+d) d+u) := by
  induction u with
  | zero => exact boolean k d
  | succ u ih => exact extend ih

theorem lower {k d u s : ℕ} (h : Works (2^d+u+1) k s) : H (k+d) d+u+1 ≤ s := by
  obtain ⟨F,hf,hm,lg,safe⟩ := sharp k d u
  by_contra! bad
  obtain ⟨T,hs,ht,K,hk,share⟩ := h F hf (by rw [filter_true_of_mem lg,hm]; omega)
  have sub : T ⊆ F.filter (K ⊆ ·) := fun A ha => mem_filter.mpr ⟨hs ha,share A ha⟩
  have := (card_le_card sub).trans (safe K hk)
  omega
end Panurge


/- Upper -/
open Finset
namespace Panurge
variable {k t : ℕ}
noncomputable def Model.system (M : Model k 5) : System k where
  U := M.U
  D := M.D
  cl := M.cl
  empty := M.bot
  bot := M.fixed M.empty
  vertex := fun _ h => M.vertex h
  lower := fun h hb => M.lower h hb
  ext := fun ha => M.ext (M.gen.mp ha).1
  ground := fun ha => M.ground _ (M.gen.mp ha).2.1
  mono := fun hb h => M.least (M.gen.mp hb).2.1 h
  price := by
    intro W hw h
    rw [M.count]
    apply M.price hw
    rcases h with h|⟨A,ha,rfl⟩
    · exact .inl h
    · exact .inr (M.gen.mp ha).2.1

theorem force {N : ℕ} (h : ∀ M : Model k t, M.G.card ≤ N) :
    Works (t+1) k (N+1) := by
  intro F hf many
  let L := F.filter (fun A => k ≤ A.card)
  have closed : Closed L := by
    intro A ha B hb
    exact mem_filter.mpr ⟨hf _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1,
      (mem_filter.mp ha).2.trans (card_le_card subset_union_left)⟩
  by_contra bad
  have safe : ∀ K : Finset ℕ, K.card = k → (L.filter fun A => K ⊆ A).card ≤ t := by
    intro K hk
    by_contra! ht
    obtain ⟨T,hs,hT⟩ := exists_subset_card_eq ht
    exact bad ⟨T,fun _ ha => (mem_filter.mp (mem_filter.mp (hs ha)).1).1,hT,
      K,hk.ge,fun _ ha => (mem_filter.mp (hs ha)).2⟩
  obtain ⟨M,eq⟩ := compress closed (card_pos.mp (Nat.zero_lt_of_lt many))
    (fun _ ha => (mem_filter.mp ha).2) safe
  exact (Nat.not_le_of_gt many) (eq ▸ h M : L.card ≤ N)

theorem six_works (k : ℕ) : Works 6 k (1 + (k+2) + (k+2).choose 2 + 1 + 1) := by
  apply force (t := 5)
  intro M
  rw [← M.card_eq]
  exact M.system.six_upper
end Panurge


/- Exact -/
open Finset
namespace Panurge
theorem H_two (k : ℕ) : H (k+2) 2 = 1 + (k+2) + (k+2).choose 2 := by
  simp [H, sum_range_succ]

theorem six (k : ℕ) : IsLeast {s | Works 6 k s} ((k^2+5*k)/2+6) := by
  have calcEq : (k^2+5*k)/2+6 = H (k+2) 2 + 1 + 1 := by
    rw [H_two,Nat.choose_two_right,show k+2-1 = k+1 by omega,
      show (k+2)*(k+1) = k^2+3*k+2 by ring]
    omega
  rw [calcEq]
  constructor
  · rw [H_two]
    exact six_works k
  · intro s hs
    exact lower (d := 2) (u := 1) hs
end Panurge


/- Layers -/
open Finset
namespace Panurge
lemma H_mono {a b : ℕ} (h : a ≤ b) (i : ℕ) : H a i ≤ H b i :=
  sum_le_sum fun j _ => Nat.choose_le_choose j h

lemma H_step (a i : ℕ) : H (a+1) (i+1) = H a i + H a (i+1) := by
  induction i with
  | zero => simp [H,sum_range_succ]; omega
  | succ i ih =>
    have step (b j : ℕ) : H b (j+1) = H b j + b.choose (j+1) := sum_range_succ _ _
    rw [step (a+1) (i+1),ih,step a (i+1),step a i,Nat.choose_succ_succ a (i+1)]
    simp only [Nat.succ_eq_add_one]
    omega

lemma H_shift (a i b : ℕ) : H (a+b) i ≤ 2^b * H a i := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, pow_succ',Nat.mul_assoc]
    refine le_trans ?_ (Nat.mul_le_mul_left 2 ih)
    cases i with
    | zero => simp [H]
    | succ i =>
      rw [H_step]
      have h : H (a+b) i ≤ H (a+b) (i+1) := by
        unfold H
        rw [sum_range_succ _ (i+1)]
        exact Nat.le_add_right _ _
      omega

lemma lower_rank {k i t n : ℕ} (hn : n ≤ k+t) (hk : 2^t * (i+1) ≤ k) :
    H n i ≤ H (k+(i+1)) (i+1) := by
  let a := k+i
  have h : 2^t * H a i ≤ ∑ j ∈ range (i+1), (a+1).choose (j+1) := by
    unfold H
    rw [mul_sum]
    apply sum_le_sum
    intro j hj
    have le : 2^t * (j+1) ≤ a+1 :=
      (Nat.mul_le_mul_left _ (mem_range.mp hj)).trans (hk.trans (by unfold a; omega))
    apply Nat.le_of_mul_le_mul_right _ (show 0 < j+1 by omega)
    rw [Nat.mul_right_comm,← Nat.add_one_mul_choose_eq]
    exact Nat.mul_le_mul_right _ le
  have g := ((H_mono (show n ≤ a+t by unfold a; omega) i).trans (H_shift a i t)).trans h
  rw [← Nat.add_assoc]
  unfold H
  rw [sum_range_succ' _ (i+1)]
  exact g.trans (Nat.le_add_right _ _)

namespace Model
variable {k t d u : ℕ} (M : Model k t) {A W : Finset ℕ}

lemma charge (hw : W ⊆ M.U) (good : W.card+k ≤ M.U.card ∨ W ∈ M.G) :
    (M.D.filter (fun B => M.cl B ⊆ W)).card + (M.U.card - (k+W.card)) ≤ t := by
  rw [M.count]
  exact M.price hw good

lemma ground_bound : M.U.card ≤ k+t := by
  have h := M.price (empty_subset _) (.inr M.empty)
  rw [card_empty] at h
  omega

lemma budget (ha : A ∈ M.D) :
    2^A.card + (M.U.card - (k+A.card)) ≤ t := by
  obtain ⟨au,ag,_⟩ := M.gen.mp ha
  let R := M.cl A \ A
  let I := R.image fun i => ({i} : Finset ℕ)
  have hd : Disjoint A.powerset I := by
    rw [disjoint_left]
    intro B hb h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact (mem_sdiff.mp hi).2 (singleton_subset_iff.mp (mem_powerset.mp hb))
  have sub : A.powerset ∪ I ⊆ M.D.filter fun B => M.cl B ⊆ M.cl A := by
    intro B hb
    apply mem_filter.mpr
    rcases mem_union.mp hb with h|h
    · have hh := mem_powerset.mp h
      exact ⟨M.lower hh ha,M.least ag (hh.trans (M.ext au))⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have hx := (mem_sdiff.mp hi).1
      exact ⟨M.vertex (M.ground _ ag hx),M.least ag (singleton_subset_iff.mpr hx)⟩
  have h := card_le_card sub
  have hi : I.card = (M.cl A).card - A.card :=
    (card_image_of_injective R (fun _ _ e => singleton_inj.mp e)).trans
      (card_sdiff_of_subset (M.ext au))
  rw [card_union_of_disjoint hd,hi,card_powerset] at h
  have := M.charge (M.ground _ ag) (.inr ag)
  omega

lemma bounded (n : ℕ) (hn : M.U.card ≤ n) (hd : ∀ A ∈ M.D, A.card ≤ d) :
    M.G.card ≤ H n d := by
  have hs : M.D ⊆ M.U.powerset.filter (fun A => A.card ≤ d) :=
    fun A ha => mem_filter.mpr ⟨mem_powerset.mpr (M.gen.mp ha).1,hd A ha⟩
  have := card_le_card hs
  rw [M.card_eq,small_count] at this
  exact this.trans (H_mono hn _)

lemma rank_le (hu : t < 2^(d+1)) (ha : A ∈ M.D) : A.card ≤ d := by
  have := M.budget ha
  by_contra! bad
  have := Nat.pow_le_pow_right (by decide : 0 < 2) bad
  omega

lemma reduce_rank (i : ℕ) (hk : 2^t * (i+1) ≤ k) (ht : t < 2^(i+1+1)) :
    M.G.card ≤ H (k+(i+1)) (i+1) ∨
      (k+(i+1) < M.U.card ∧ 2^(i+1) + (M.U.card - (k+(i+1))) ≤ t) := by
  by_cases hn : M.U.card ≤ k+(i+1)
  · exact .inl (M.bounded _ hn (fun _ ha => M.rank_le ht ha))
  by_cases he : ∃ A ∈ M.D, A.card = i+1
  · obtain ⟨A,ha,hc⟩ := he
    have h := M.budget ha
    rw [hc] at h
    exact .inr ⟨by omega,h⟩
  · push Not at he
    exact .inl ((M.bounded _ le_rfl (d := i) (fun A ha => by
      have := M.rank_le ht ha
      have := he A ha
      omega)).trans (lower_rank M.ground_bound hk))
end Model
end Panurge


/- Powers -/
open Finset
namespace Panurge
lemma power_works (d k : ℕ) (hd : 0 < d) (hk : 2^(2^d)*d ≤ k) :
    Works (2^d+1) k (H (k+d) d + 1) := by
  apply force
  intro M
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have ht : 2^(i+1) < 2^(i+1+1) := by
    rw [pow_succ _ (i+1)]
    have := Nat.two_pow_pos (i+1)
    omega
  rcases M.reduce_rank i hk ht with h|⟨a,b⟩
  · exact h
  · omega

theorem power_exact (d k : ℕ) (hd : 0 < d) (hk : 2^(2^d)*d ≤ k) :
    IsLeast {s | Works (2^d+1) k s} (H (k+d) d+1) :=
  ⟨power_works d k hd hk,fun _ hs => lower (d := d) (u := 0) hs⟩

theorem five (k : ℕ) : IsLeast {s | Works 5 k s} (H (k+2) 2+1) := by
  refine ⟨force (t := 4) ?_,fun _ hs => lower (d := 2) (u := 0) hs⟩
  intro M
  by_cases hn : M.U.card ≤ k+2
  · exact M.bounded _ hn fun _ ha => M.rank_le (by decide) ha
  have h := M.price (empty_subset _) (.inr M.empty)
  have h1 : 0 < (M.G.filter (· ⊆ ∅)).card :=
    card_pos.mpr ⟨∅,mem_filter.mpr ⟨M.empty,Subset.rfl⟩⟩
  rw [card_empty] at h
  have hlow : ∀ A ∈ M.D, A.card ≤ 1 := by
    intro A ha
    have ht := M.rank_le (d := 2) (by decide) ha
    have hb := M.budget ha
    by_contra! bad
    rw [show A.card = 2 by omega] at hb
    omega
  have hbound := M.bounded _ (show M.U.card ≤ k+3 by omega) hlow
  have one := Nat.choose_le_choose 2 (show 2 ≤ k+2 by omega)
  rw [Nat.choose_self] at one
  simp only [H,sum_range_succ,sum_range_zero,Nat.choose_zero_right,Nat.choose_one_right] at hbound ⊢
  omega
end Panurge


/- Local -/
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


/- Count -/
open Finset
namespace Panurge

lemma total_le {α β : Type} [DecidableEq α] [DecidableEq β]
    (I : Finset α) (J : Finset β) (f : α → Finset β) (b : ℕ)
    (sub : ∀ i ∈ I, f i ⊆ J)
    (cost : ∀ j ∈ J, (I.filter (fun i => j ∈ f i)).card ≤ b) :
    (∑ i ∈ I, (f i).card) ≤ J.card * b := by
  classical
  calc
    _ = ∑ i ∈ I, ∑ j ∈ J, if j ∈ f i then 1 else (0 : ℕ) := by
      apply sum_congr rfl
      intro i hi
      rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (sub i hi)]
      simp
    _ = ∑ j ∈ J, (I.filter (fun i => j ∈ f i)).card := by
      rw [sum_comm]; simp
    _ ≤ ∑ _j ∈ J, b := sum_le_sum cost
    _ = _ := by simp

lemma simple_sum {α : Type} {I : Finset α} {f : α → ℕ} {b : ℕ}
    (h : ∀ i ∈ I, f i ≤ b) : ∑ i ∈ I, f i ≤ I.card*b := by
  simpa using (sum_le_sum h : _ ≤ ∑ _i ∈ I, b)

lemma cover_bound {α β : Type} [DecidableEq β]
    (I : Finset α) (J : Finset β) (f : α → Finset β) (b : ℕ)
    (sub : ∀ j ∈ J, ∃ i ∈ I, j ∈ f i)
    (size : ∀ i ∈ I, (f i).card ≤ b) : J.card ≤ I.card * b :=
  (card_le_card (show J ⊆ I.biUnion f from fun j hj =>
    mem_biUnion.mpr (sub j hj))).trans (card_biUnion_le.trans (simple_sum size))

lemma H_le {n : ℕ} (hn : 0 < n) (r : ℕ) : H n r ≤ (r+1)*n^r := by
  unfold H
  rw [← card_range (r+1)]
  simp only [card_range]
  exact (simple_sum (I := range (r+1)) (f := n.choose) (b := n^r) fun i hi =>
    (Nat.choose_le_pow n i).trans (Nat.pow_le_pow_right hn (Nat.le_of_lt_succ (mem_range.mp hi)))).trans
      (by rw [card_range])

def K (r : ℕ) := (r+2)^r * r.factorial

lemma bin_lower {n m r : ℕ} (hn : r ≤ m) (hm : n ≤ m+2) :
    n^r ≤ K r * m.choose r := by
  unfold K
  rw [mul_assoc,← Nat.descFactorial_eq_factorial_mul_choose]
  have h : n ≤ (r+2)*(m+1-r) := by
    have h1 : r*(1:ℕ) ≤ r*(m+1-r) := Nat.mul_le_mul_left _ (by omega)
    nlinarith [Nat.sub_add_cancel (show r ≤ m+1 by omega)]
  exact (Nat.pow_le_pow_left h r).trans (by
    rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _))

lemma extensions {R P : Pt} {a b : ℕ} (hp : P ⊆ R) (hc : P.card = a) :
    ((R.powersetCard (a+b)).filter (P ⊆ ·)).card = (R.card-a).choose b := by
  let L := (R \ P).powersetCard b
  have e : L.image (P ∪ ·) = (R.powersetCard (a+b)).filter (P ⊆ ·) := by
    ext B
    simp only [L,mem_image,mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨C,⟨cs,cc⟩,rfl⟩
      have hd : Disjoint P C := disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp (cs hi')).2 hi
      exact ⟨⟨union_subset hp (cs.trans sdiff_subset),by rw [card_union_of_disjoint hd,hc,cc]⟩,subset_union_left⟩
    · rintro ⟨⟨bs,bc⟩,pb⟩
      exact ⟨B \ P,⟨by grind,by rw [card_sdiff_of_subset pb]; omega⟩,union_sdiff_of_subset pb⟩
  have inj : Set.InjOn (P ∪ ·) ↑L := by
    intro A ha B hb eq
    have sa : A ⊆ R \ P := (mem_powersetCard.mp ha).1
    have sb : B ⊆ R \ P := (mem_powersetCard.mp hb).1
    dsimp at eq
    ext x
    have eqx : x ∈ P ∪ A ↔ x ∈ P ∪ B := by rw [eq]
    grind
  rw [← e,card_image_of_injOn inj]
  unfold L
  rw [card_powersetCard,card_sdiff_of_subset hp,hc]

lemma many_extensions {R : Pt} {F : Family} {a b : ℕ}
    (h : ∀ A ∈ F, A ⊆ R ∧ A.card = a)
    (bad : Family) (exclude : ∀ A ∈ F, ∀ B ∈ R.powersetCard (a+b), A ⊆ B → B ∈ bad)
    (size : ∀ B ∈ bad, B.card ≤ a+b) :
    F.card * (R.card-a).choose b ≤ bad.card * 2^(a+b) := by
  let f := fun A : Pt => (R.powersetCard (a+b)).filter (A ⊆ ·)
  have hl : F.card * (R.card-a).choose b = ∑ A ∈ F, (f A).card := by
    rw [← sum_congr (s₁ := F) (f := fun _ => (R.card-a).choose b) (g := fun A => (f A).card)
      rfl (fun A ha => (extensions (h A ha).1 (h A ha).2).symm)]
    simp
  rw [hl]
  refine total_le F bad f _ (fun A ha B hb => exclude A ha B (mem_filter.mp hb).1 (mem_filter.mp hb).2) ?_
  intro B hb
  have sub : (F.filter fun A => B ∈ f A) ⊆ B.powerset := fun A ha =>
    mem_powerset.mpr (mem_filter.mp (mem_filter.mp ha).2).2
  exact (card_le_card sub).trans (by rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) (size B hb))

noncomputable def extBad (F : Family) (R B : Pt) :=
  R.filter fun x => x ∉ B ∧ insert x B ∈ F

lemma total_ext (F : Family) (R : Pt) (I : Family) (r : ℕ)
    (h : ∀ B ∈ I, B.card = r) :
    ∑ B ∈ I, (extBad F R B).card ≤ F.card * 2^(r+1) := by
  let f := fun B : Pt => (extBad F R B).image (fun x => insert x B)
  have eq : ∀ B ∈ I, (extBad F R B).card = (f B).card := by
    intro B _
    symm
    apply card_image_of_injOn
    intro i hi j hj e
    have hn := (mem_filter.mp hi).2.1
    dsimp at e
    have hh : i ∈ insert j B := by rw [← e]; simp
    simpa [hn] using hh
  rw [sum_congr rfl eq]
  apply total_le
  · intro B _ A ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hx).2.2
  · intro A _
    let G := I.filter fun B => A ∈ f B
    have sub : G ⊆ A.powerset := by
      intro B hb
      obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_filter.mp hb).2
      exact mem_powerset.mpr (subset_insert _ _)
    by_cases hg : G.Nonempty
    · obtain ⟨B,hb⟩ := hg
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hb).2
      apply (card_le_card sub).trans
      rw [card_powerset,card_insert_of_notMem (mem_filter.mp hx).2.1,h B (mem_filter.mp hb).1]
    · change G.card ≤ _
      rw [not_nonempty_iff_eq_empty.mp hg,card_empty]
      exact Nat.zero_le _
end Panurge


/- Holes -/
open Finset
namespace Panurge
lemma H_diff {n a b r : ℕ} (h : a+b ≤ n) :
    H (a+b) (r+1) ≤ H a (r+1) + b * H n r := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc,H_step,Nat.succ_mul]
    have := H_mono (show a+b ≤ n by omega) r
    specialize ih (by omega)
    omega

lemma bound_choose {a b r : ℕ} (h : a ≤ b) (hr : 1 ≤ r) (hb : 0 < b) :
    H b r ≤ a.choose r + ((b-a)+1)*(r*b^(r-1)) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have q := H_diff (a := a) (b := b-a) (r := j) (n := b) (by omega)
  rw [Nat.add_sub_of_le h] at q
  rw [show H a (j+1) = H a j + a.choose (j+1) from sum_range_succ _ _] at q
  have bnd := H_le hb j
  have h1 := (H_mono h j).trans bnd
  have h2 := Nat.mul_le_mul_left (b-a) bnd
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.add_mul,one_mul] at *
  omega

namespace Scene
variable {r u v : ℕ} (S : Scene r u v) {R : Pt}
noncomputable def holes (R : Pt) (i : ℕ) := R.powersetCard i \ S.D
noncomputable def miss := S.holes S.U (r+1)
noncomputable def extra (R : Pt) := S.D.filter (fun A => ¬ A ⊆ R)
abbrev n := S.U.card
lemma pos : 0 < S.n := by unfold n U; have := S.room; omega

lemma defect (hr : R.card = S.k+(r+1)) :
    (S.holes R (r+1)).card + u < (S.extra R).card := by
  let F := S.D.filter (· ⊆ R)
  have hd : Disjoint F (S.holes R (r+1)) :=
    disjoint_left.mpr fun _ hf hh => (mem_sdiff.mp hh).2 (mem_filter.mp hf).1
  have hsub : F ∪ S.holes R (r+1) ⊆ R.powerset.filter fun A => A.card ≤ r+1 := by
    intro A ha
    rcases mem_union.mp ha with h|h
    · exact mem_filter.mpr ⟨mem_powerset.mpr (mem_filter.mp h).2,S.rank _ (mem_filter.mp h).1⟩
    · obtain ⟨sub,c⟩ := mem_powersetCard.mp (mem_sdiff.mp h).1
      exact mem_filter.mpr ⟨mem_powerset.mpr sub,c.le⟩
  have e := card_le_card hsub
  rw [card_union_of_disjoint hd,small_count,hr] at e
  have eq : F.card + (S.extra R).card = S.D.card := card_filter_add_card_filter_not (s := S.D) (· ⊆ R)
  have h := S.large
  change H _ _ + u < S.D.card at h
  omega

lemma global_bound : S.miss.card ≤ v * H S.n r := by
  have sub : S.D ∪ S.miss ⊆ S.U.powerset.filter fun A => A.card ≤ r+1 := by
    intro A ha
    rcases mem_union.mp ha with h|h
    · exact mem_filter.mpr ⟨mem_powerset.mpr (S.sub h),S.rank _ h⟩
    · obtain ⟨s,c⟩ := mem_powersetCard.mp (mem_sdiff.mp h).1
      exact mem_filter.mpr ⟨mem_powerset.mpr s,c.le⟩
  have e := card_le_card sub
  rw [card_union_of_disjoint (show Disjoint S.D S.miss from disjoint_sdiff_self_right),
    small_count] at e
  have g := H_diff (r := r) (n := S.n) S.room.ge
  rw [← S.room] at g
  have h := S.large
  unfold n U D at *
  omega

def C (r : ℕ) := 2^(r+1) * K (r-1)
lemma edges (hr : 1 ≤ r) (size : r+1 ≤ R.card) :
    (S.holes R 2).card * R.card^(r-1) ≤ (S.holes R (r+1)).card * C r := by
  have eq : 2+(r-1) = r+1 := by omega
  have g := many_extensions (R := R) (a := 2) (b := r-1) (F := S.holes R 2)
    (fun _ ha => mem_powersetCard.mp (mem_sdiff.mp ha).1)
    (S.holes R (r+1)) (by
      rw [eq]
      intro A ha B hb h
      exact mem_sdiff.mpr ⟨hb,fun hh => (mem_sdiff.mp ha).2 (S.m.lower h hh)⟩)
    (by rw [eq]; exact fun _ hb => (mem_powersetCard.mp (mem_sdiff.mp hb).1).2.le)
  rw [eq] at g
  have lower := bin_lower (m := R.card-2) (r := r-1) (n := R.card) (by omega) (by omega)
  calc
    _ ≤ _ := Nat.mul_le_mul_left _ lower
    _ = _ := by rw [mul_left_comm, mul_comm (K _)]
    _ ≤ _ := Nat.mul_le_mul_right _ g
    _ = _ := by rw [mul_assoc]; rfl

lemma sparse (hr : 1 ≤ r) : (S.holes S.U 2).card ≤ v*(r+1)*C r * S.n := by
  have size : r+1 ≤ S.U.card := by have := S.room; unfold U; omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos S.pos (r-1))
  calc
    _ ≤ _ := S.edges hr size
    _ ≤ (v*((r+1)*S.n^r))*C r := Nat.mul_le_mul_right _ (S.global_bound.trans
      (Nat.mul_le_mul_left _ (H_le S.pos r)))
    _ = _ := by rw [mul_assoc (v*(r+1)*C r),← pow_succ',Nat.sub_add_cancel hr]; ring

lemma degree : ∑ x ∈ S.U, (S.adj x).card ≤ (S.holes S.U 2).card * 2 := by
  let f := fun x : ℕ => (S.adj x).image (fun y => ({x,y} : Pt))
  have eq : ∀ x ∈ S.U, (S.adj x).card = (f x).card := by
    intro x _
    symm
    apply card_image_of_injOn
    intro i hi j _ e
    have hn := (mem_filter.mp hi).2.1
    dsimp at e
    have hh : i ∈ ({x,j} : Pt) := by rw [← e]; simp
    simpa [hn] using hh
  rw [sum_congr rfl eq]
  apply total_le
  · intro x hx A ha
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    obtain ⟨yu,ne,no⟩ := mem_filter.mp hy
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨by grind,by simp [Ne.symm ne]⟩,no⟩
  · intro A ha
    have sub : (S.U.filter fun i => A ∈ f i) ⊆ A := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp (mem_filter.mp hi).2
      simp
    exact (card_le_card sub).trans (mem_powersetCard.mp (mem_sdiff.mp ha).1).2.le
end Scene
end Panurge


/- Round -/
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


/- Rounding -/
open Finset
namespace Panurge

lemma ext_charge {F I : Family} {R : Pt} {r b : ℕ}
    (hc : ∀ B ∈ I, B.card = r)
    (hl : ∀ B ∈ I, b ≤ (extBad F R B).card) :
    b * I.card ≤ F.card * 2^(r+1) := by
  have h := (sum_le_sum hl).trans (total_ext F R I r hc)
  simpa [Nat.mul_comm b I.card] using h

namespace Scene
variable {r u v : ℕ} (S : Scene r u v) {R : Pt}

def D0 (r v : ℕ) := 2^v*(r+1)
def D1 (r : ℕ) := 2^r*K r + (r+1)^r
def D2 (r v : ℕ) := (2*r+2)*2*D0 r v*C r + 1
def D3 (r v : ℕ) := D0 r v * D1 r * 2^(r+1) + r+v+2

lemma few (hr : R.card = S.k+(r+1)) (ru : R ⊆ S.U) :
    (S.holes R (r+1)).card ≤ D0 r v * ((S.link R).card+1)^r := by
  have h := (S.extra_le R)
  rw [card_sdiff_of_subset ru,show S.U.card - R.card = v by
    have := S.room; unfold U; omega] at h
  have he := S.defect hr
  have g := (H_mono (Nat.le_succ (S.link R).card) r).trans (H_le (Nat.succ_pos _) r)
  unfold D0
  rw [mul_assoc]
  exact (show (S.holes R (r+1)).card ≤ (S.extra R).card by omega).trans
    (h.trans (Nat.mul_le_mul_left _ g))

lemma endpoints (hr : R.card = S.k+(r+1)) (ru : R ⊆ S.U) (r2 : 2 ≤ r)
    (small : D2 r v * ((S.link R).card+1) ≤ R.card) :
    (2*r+2)*(S.ends R).card < (S.link R).card+1 := by
  let s := (S.link R).card+1
  have sp : 0 < s := Nat.succ_pos _
  have p : D2 r v * s^(r-1) ≤ R.card^(r-1) := by
    have eq : r-1 = (r-2)+1 := by omega
    have h : s ≤ R.card := le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) small
    rw [eq,pow_succ',pow_succ',← mul_assoc]
    exact Nat.mul_le_mul small (Nat.pow_le_pow_left h _)
  have e := S.edges (by omega) (R := R) (by omega)
  have he : (S.ends R).card * (D2 r v * s^(r-1)) ≤ 2 * (D0 r v*s^r) * C r := by
    calc
      _ ≤ ((S.holes R 2).card*2)*R.card^(r-1) := Nat.mul_le_mul (S.ends_le R) p
      _ = 2*((S.holes R 2).card*R.card^(r-1)) := by ring
      _ ≤ 2*((D0 r v*s^r)*C r) := Nat.mul_le_mul_left _
        (e.trans (Nat.mul_le_mul_right _ (S.few hr ru)))
      _ = _ := by ring
  by_contra! hn
  have hf : s * (D2 r v*s^(r-1)) ≤ (2*r+2)*(2*(D0 r v*s^r)*C r) :=
    (Nat.mul_le_mul_right _ hn).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ he)
  rw [mul_left_comm,← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ r)] at hf
  have pp := pow_pos sp r
  unfold D2 at hf
  nlinarith only [hf,pp]

lemma bases (hr : R.card = S.k+(r+1))
    (he : (2*r+2)*(S.ends R).card < (S.link R).card+1) :
    ∃ I : Family, ((S.link R).card+1)^r ≤ D1 r * I.card ∧
    ∀ B ∈ I, B.card = r ∧ B ⊆ R ∧ Disjoint B (S.ends R) ∧
       (B ⊆ S.link R ∨ S.link R ⊆ B) := by
  let L := S.link R
  let P := L \ S.ends R
  have lr : L ⊆ R := filter_subset _ _
  have h : L.card ≤ P.card + (S.ends R).card :=
    (card_le_card (show L ⊆ P ∪ S.ends R by unfold P; grind)).trans (card_union_le _ _)
  change (2*r+2)*(S.ends R).card < L.card+1 at he
  by_cases hrp : r ≤ P.card
  · have le : L.card + 1 ≤ 2*(P.card+2) := by nlinarith
    refine ⟨P.powersetCard r,?_,?_⟩
    · rw [card_powersetCard]
      apply (Nat.pow_le_pow_left le r).trans
      rw [mul_pow]
      exact (Nat.mul_le_mul_left _ (bin_lower hrp le_rfl)).trans (by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    · intro B hb
      obtain ⟨bp,hb⟩ := mem_powersetCard.mp hb
      exact ⟨hb,(bp.trans sdiff_subset).trans lr,disjoint_left.mpr
        (fun _ hi => (mem_sdiff.mp (bp hi)).2),.inl (bp.trans sdiff_subset)⟩
  · have hz : (S.ends R).card = 0 := by
      by_contra! hn
      nlinarith [Nat.mul_le_mul_left r (show 1 ≤ (S.ends R).card by omega)]
    obtain ⟨B,lb,br,hb⟩ := exists_subsuperset_card_eq lr (show L.card ≤ r by omega) (by omega)
    refine ⟨{B},?_,?_⟩
    · rw [card_singleton,mul_one]
      exact (Nat.pow_le_pow_left (show L.card+1 ≤ r+1 by omega) r).trans (Nat.le_add_left _ _)
    · intro A ha
      rw [mem_singleton.mp ha]
      exact ⟨hb,br,by simp [card_eq_zero.mp hz],.inr lb⟩

theorem rounding (hr : R.card = S.k+(r+1)) (ru : R ⊆ S.U) (r2 : 2 ≤ r)
    (small : D2 r v * ((S.link R).card+1) ≤ R.card) (big : D3 r v ≤ R.card) : False := by
  obtain ⟨I,hi,g⟩ := S.bases hr (S.endpoints hr ru r2 small)
  have h := ext_charge (R := R) (F := S.holes R (r+1)) (I := I) (r := r)
    (b := R.card - (r+(v+1))) (fun B hb => (g B hb).1)
    (fun B hb => by
      obtain ⟨hc,br,clean,hh⟩ := g B hb
      have := S.scarce hr ru hc br clean hh
      omega)
  have ip : 0 < I.card := by
    have := pow_pos (Nat.succ_pos (S.link R).card) r
    by_contra! hz
    rw [show I.card = 0 by omega,mul_zero] at hi
    exact this.not_ge hi
  have up := h.trans (Nat.mul_le_mul_right _ ((S.few hr ru).trans (Nat.mul_le_mul_left _ hi)))
  rw [← mul_assoc, mul_right_comm (D0 r v * D1 r)] at up
  have := Nat.le_of_mul_le_mul_right up ip
  unfold D3 at big
  omega

end Scene
end Panurge


/- Light -/
open Finset
namespace Panurge.Scene
variable {r u v : ℕ} (S : Scene r u v) {R B A : Pt}

noncomputable def faults (R : Pt) := (R.powersetCard (r+1)).filter fun A =>
  ¬ (A ∈ S.D ∧ S.cl A ⊆ A ∪ (S.U \ R))
noncomputable def cost (R B : Pt) := (S.halo B (S.U \ R)).card
noncomputable def thin (R : Pt) := (R.powersetCard r).filter fun B => S.cost R B < v
noncomputable def rich (R : Pt) := (R.powersetCard r).filter fun B => v < S.cost R B
noncomputable def flaws (R : Pt) := S.faults R ∪ (S.rich R).biUnion
  (fun B => R.image (fun x => insert x B))
noncomputable def light (b : ℕ) := S.U.filter fun z => (S.adj z).card ≤ b

lemma fault_mem (a : A ⊆ R) (hc : A.card = r+1) (h : A ∉ S.faults R) :
    A ∈ S.D ∧ S.cl A ⊆ A ∪ (S.U \ R) := by
  by_contra hn
  exact h (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨a,hc⟩,hn⟩)

lemma heavy_count (hr : 1 ≤ r) (b : ℕ) :
    b * (S.n - (S.light b).card) ≤ (v*(r+1)*C r * S.n)*2 := by
  let Z := S.U \ S.light b
  have h : b * Z.card ≤ ∑ x ∈ Z, (S.adj x).card := by
    have le : ∀ x ∈ Z, b ≤ (S.adj x).card := by
      intro x hx
      obtain ⟨hu,hn⟩ := mem_sdiff.mp hx
      exact le_of_not_ge fun h => hn (mem_filter.mpr ⟨hu,h⟩)
    simpa [mul_comm b Z.card] using sum_le_sum le
  unfold Z at h
  rw [card_sdiff_of_subset (show S.light b ⊆ S.U from filter_subset _ _)] at h
  exact h.trans ((sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => Nat.zero_le _)).trans
    (S.degree.trans (Nat.mul_le_mul_right _ (S.sparse hr))))

lemma two (ha : A ∈ S.D) (hc : A.card = r+1) {z : ℕ} (hz : z ∈ S.cl A) (hn : z ∉ A) :
    ∃ i ∈ S.adj z, ∃ j ∈ S.adj z, i ≠ j ∧ ({i,j} : Pt) ⊆ A := by
  obtain ⟨B,ba,hb⟩ := exists_subset_card_eq (show r ≤ A.card by omega)
  obtain ⟨i,hi,iz⟩ := S.partner ha hc hz hn hb ba
  have ia := ba hi
  obtain ⟨j,hj,jz⟩ := S.partner ha hc hz hn
    (show (A.erase i).card = r by rw [card_erase_of_mem ia,hc]; omega) (erase_subset _ _)
  exact ⟨i,iz,j,jz,Ne.symm (mem_erase.mp hj).1,by grind⟩

def F0 (r v b : ℕ) := v*(r+1)+b*b

lemma fault_bound (hr : 1 ≤ r) (b : ℕ) :
    (S.faults (S.light b)).card ≤ F0 r v b * S.n^r := by
  let L := S.light b
  have lu : L ⊆ S.U := filter_subset _ _
  let f := fun z => (L.powersetCard (r+1)).filter fun A =>
    ∃ i ∈ S.adj z, ∃ j ∈ S.adj z, i ≠ j ∧ ({i,j} : Pt) ⊆ A
  have sub : S.faults L ⊆ S.miss ∪ L.biUnion f := by
    intro A hA
    obtain ⟨hs,no⟩ := mem_filter.mp hA
    obtain ⟨a,c⟩ := mem_powersetCard.mp hs
    by_cases ha : A ∈ S.D
    · obtain ⟨z,hz,hn⟩ := not_subset.mp (show ¬ S.cl A ⊆ A ∪ (S.U \ L) from fun hh => no ⟨ha,hh⟩)
      have zu := S.m.ground _ (S.act ha) hz
      have zl : z ∈ L := by change z ∈ S.U at zu; grind
      exact mem_union_right _ (mem_biUnion.mpr
        ⟨z,zl,mem_filter.mpr ⟨hs,S.two ha c hz (by grind)⟩⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨a.trans lu,c⟩,ha⟩)
  have sz : ∀ z ∈ L, (f z).card ≤ b*b*S.n^(r-1) := by
    intro z hz
    let I := S.adj z ×ˢ S.adj z
    let g := fun p : ℕ × ℕ => (L.powersetCard (r+1)).filter
      (fun A => p.1 ≠ p.2 ∧ ({p.1,p.2} : Pt) ⊆ A)
    have h : I.card ≤ b*b := by
      rw [show I.card = _ from card_product _ _]
      exact Nat.mul_le_mul (mem_filter.mp hz).2 (mem_filter.mp hz).2
    refine le_trans (cover_bound I (f z) g (S.n^(r-1)) ?_ ?_) (Nat.mul_le_mul_right _ h)
    · intro A ha
      obtain ⟨c,i,hi,j,hj,n,p⟩ := mem_filter.mp ha
      exact ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,mem_filter.mpr ⟨c,n,p⟩⟩
    · rintro ⟨i,j⟩ _
      by_cases hg : (g (i,j)).Nonempty
      · obtain ⟨A,ha⟩ := hg
        obtain ⟨c,ne,ss⟩ := mem_filter.mp ha
        have hl : ({i,j} : Pt) ⊆ L := ss.trans (mem_powersetCard.mp c).1
        have e := extensions (a := 2) (b := r-1) hl (card_eq_two.mpr ⟨_,_,ne,rfl⟩)
        rw [show 2+(r-1) = r+1 by omega] at e
        have subg : g (i,j) ⊆ (L.powersetCard (r+1)).filter (({i,j} : Pt) ⊆ ·) := by
          intro T ht
          exact mem_filter.mpr ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2.2⟩
        apply (card_le_card subg).trans
        rw [e]
        exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ((Nat.sub_le _ _).trans (card_le_card lu)) _)
      · rw [not_nonempty_iff_eq_empty.mp hg,card_empty]; exact Nat.zero_le _
  have g := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (S.global_bound.trans (Nat.mul_le_mul_left _ (H_le S.pos r)))
      (card_biUnion_le.trans ((simple_sum sz).trans (Nat.mul_le_mul_right _ (card_le_card lu))))))
  refine g.trans ?_
  change v*((r+1)*S.n^r) + S.n*(b*b*S.n^(r-1)) ≤ _
  rw [mul_left_comm S.n,← pow_succ',Nat.sub_add_cancel hr]
  unfold F0
  exact le_of_eq (by ring)
end Panurge.Scene


/- Density -/
open Finset
namespace Panurge

lemma ext_partition (F : Family) (R B : Pt) :
    R.card ≤ B.card + (extBad F R B).card + ((R \ B).filter fun x => insert x B ∉ F).card := by
  let T := (R \ B).filter fun x => insert x B ∉ F
  have sub : R ⊆ (B ∪ extBad F R B) ∪ T := by unfold T extBad; grind
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) le_rfl))

namespace Scene
variable {r u v : ℕ} (S : Scene r u v) {R B A : Pt}

lemma thin_charge (R : Pt) :
    (R.card-(r+(v+1))) * (S.thin R).card ≤ (S.faults R).card * 2^(r+1) := by
  apply ext_charge (R := R) (fun _ h => (mem_powersetCard.mp (mem_filter.mp h).1).2)
  intro B hb
  obtain ⟨h,low⟩ := mem_filter.mp hb
  obtain ⟨br,hc⟩ := mem_powersetCard.mp h
  let T := (R \ B).filter fun x => insert x B ∉ S.faults R
  have le : T.card ≤ v+1 := by
    by_contra! big
    have fan := S.fan (X := S.halo B (S.U \ R)) hc big (by
      intro x hx
      obtain ⟨hx',hn⟩ := mem_filter.mp hx
      obtain ⟨xr,xb⟩ := mem_sdiff.mp hx'
      have sz : (insert x B).card = r+1 := by rw [card_insert_of_notMem xb,hc]
      obtain ⟨ha,sub⟩ := S.fault_mem (insert_subset xr br) sz hn
      exact ⟨xb,ha,S.outside ha sz hc (subset_insert _ _) sub⟩) (le_of_lt low)
    exact (ne_of_lt low) fan.1
  have hpart := ext_partition (S.faults R) R B
  unfold T at le
  omega

lemma costs_le (ru : R ⊆ S.U) :
    (∑ B ∈ R.powersetCard r, S.cost R B) ≤ S.miss.card := by
  let f := fun B => (S.halo B (S.U \ R)).image (fun z => insert z B)
  have eq : ∀ B ∈ R.powersetCard r, S.cost R B = (f B).card := by
    intro B hb
    have br := (mem_powersetCard.mp hb).1
    symm
    apply card_image_of_injOn
    intro x hx y _ e
    have hn := (mem_sdiff.mp (mem_filter.mp hx).1).2
    dsimp at e
    have hh : x ∈ insert y B := by rw [← e]; simp
    exact (mem_insert.mp hh).resolve_right fun h => hn (br h)
  rw [sum_congr rfl eq]
  apply le_trans (total_le _ S.miss f 1 ?_ ?_) (by simp)
  · intro B hb A ha
    obtain ⟨br,c⟩ := mem_powersetCard.mp hb
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    obtain ⟨hzu,i,hi,iz⟩ := mem_filter.mp hz
    obtain ⟨zu,zr⟩ := mem_sdiff.mp hzu
    have zb : z ∉ B := fun h => zr (br h)
    exact mem_sdiff.mpr ⟨mem_powersetCard.mpr
      ⟨insert_subset zu (br.trans ru),by rw [card_insert_of_notMem zb,c]⟩,
      fun h => (mem_filter.mp iz).2.2 (S.m.lower (by grind) h)⟩
  · intro A _
    have e : ∀ B ∈ R.powersetCard r, A ∈ f B → A ∩ R = B := by
      intro B hb ha
      have br := (mem_powersetCard.mp hb).1
      obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
      have zr := (mem_sdiff.mp (mem_filter.mp hz).1).2
      ext; grind
    apply card_le_one.mpr
    intro B hb C hc
    exact (e B (mem_filter.mp hb).1 (mem_filter.mp hb).2).symm.trans
      (e C (mem_filter.mp hc).1 (mem_filter.mp hc).2)

lemma rich_bound (hr : 1 ≤ r) (ru : R ⊆ S.U) :
    (S.rich R).card ≤ v*(S.thin R).card +
      v * ((S.n - R.card + 1)*(r*S.n^(r-1))) := by
  let I := R.powersetCard r
  have g : ∀ B ∈ I, v + (if v < S.cost R B then 1 else 0) ≤
      S.cost R B + (if S.cost R B < v then v else 0) := by
    intro B _
    split_ifs <;> omega
  have h := sum_le_sum g
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter] at h
  simp at h
  change I.card*v + (S.rich R).card ≤ (∑ B ∈ I, S.cost R B) + (S.thin R).card*v at h
  have hh := (S.costs_le ru).trans (S.global_bound.trans
    (Nat.mul_le_mul_left _ (bound_choose (card_le_card ru) hr S.pos)))
  rw [mul_add,mul_comm v (R.card.choose r)] at hh
  change (∑ B ∈ I, S.cost R B) ≤ _ at hh
  have c : I.card = R.card.choose r := card_powersetCard _ _
  rw [c] at h
  rw [mul_comm v (S.thin R).card]
  omega

def F1 (r v b : ℕ) := F0 r v b + v*(4*(F0 r v b * 2^(r+1)))
lemma flaw_bound (hr : 1 ≤ r) (b : ℕ)
    (sz : 2*S.n ≤ 4*((S.light b).card - (r+(v+1)))) :
    (S.flaws (S.light b)).card ≤
      (F1 r v b + v*r*(S.n-(S.light b).card+1))*S.n^r := by
  let L := S.light b
  have lu : L ⊆ S.U := filter_subset _ _
  have hl : L.card ≤ S.n := card_le_card lu
  have h1 := S.fault_bound hr b
  have h2 : S.n * (S.thin L).card ≤ 4*(F0 r v b*S.n^r*2^(r+1)) := by
    have hle : S.n ≤ 4*(L.card-(r+(v+1))) := by unfold L; omega
    apply (Nat.mul_le_mul_right _ hle).trans
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ ((S.thin_charge L).trans (Nat.mul_le_mul_right _ h1))
  have h3 := Nat.mul_le_mul_left S.n (S.rich_bound hr lu)
  rw [mul_add,mul_left_comm S.n v,mul_left_comm S.n v,mul_left_comm S.n (_+1),
      mul_left_comm S.n r,← pow_succ',Nat.sub_add_cancel hr] at h3
  have h4 := h3.trans (Nat.add_le_add (Nat.mul_le_mul_left v h2) le_rfl)
  have h5 : ((S.rich L).biUnion (fun B => L.image (fun x => insert x B))).card ≤
      S.n * (S.rich L).card := by
    rw [mul_comm]
    exact card_biUnion_le.trans (simple_sum (fun _ _ => card_image_le.trans hl))
  have hb := (card_union_le (S.faults L) _).trans (Nat.add_le_add h1 (h5.trans h4))
  apply hb.trans
  unfold F1 L
  exact le_of_eq (by ring)
end Scene
end Panurge


/- Core -/
open Finset
namespace Panurge.Scene
variable {r u v : ℕ} (S : Scene r u v) {R B P X A : Pt} {p : ℕ}

def volume (r p : ℕ) := 2 * p * p^r * K r * 2^(r+1)

lemma select_base (hp : S.n ≤ p*P.card) (big : p*(2*(r+(v+1))+1) ≤ S.n)
    (dense : volume r p * (S.flaws R).card < S.n * S.n^r) :
    ∃ B ⊆ P, B.card = r ∧
      2*p*(extBad (S.flaws R) P B).card < S.n ∧
      v+1 < ((P \ B).filter fun x => insert x B ∉ S.flaws R).card := by
  have pos : 0 < p := Nat.pos_of_ne_zero (by intro he; rw [he,zero_mul] at hp; have := S.pos; omega)
  have hlarge := Nat.le_of_mul_le_mul_left (big.trans hp) pos
  have hh : ∃ B ∈ P.powersetCard r, 2*p*(extBad (S.flaws R) P B).card < S.n := by
    by_contra! bad
    let I := P.powersetCard r
    have s := total_ext (S.flaws R) P I r (fun B hb => (mem_powersetCard.mp hb).2)
    have hsum := sum_le_sum bad
    rw [← mul_sum] at hsum
    simp only [sum_const,card_powersetCard] at hsum
    have h : S.n * P.card.choose r ≤ 2*p*((S.flaws R).card * 2^(r+1)) := by
      apply le_trans _ (Nat.mul_le_mul_left _ s)
      simpa [mul_comm S.n] using hsum
    have hpow := (Nat.pow_le_pow_left hp r).trans (by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (bin_lower (m := P.card) (r := r) (n := P.card) (by omega) (by omega)) :
      (p*P.card)^r ≤ p^r*(K r*P.card.choose r))
    apply dense.not_ge
    calc
      _ ≤ _ := Nat.mul_le_mul_left S.n hpow
      _ = p^r*K r*(S.n*P.card.choose r) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ h
      _ = _ := by unfold volume; ring
  obtain ⟨B,hb,h⟩ := hh
  obtain ⟨bp,hc⟩ := mem_powersetCard.mp hb
  refine ⟨B,bp,hc,h,?_⟩
  rw [mul_comm 2 p,mul_assoc] at h
  have := Nat.lt_of_mul_lt_mul_left (h.trans_le hp)
  have := ext_partition (S.flaws R) P B
  omega

lemma face (ha : A ⊆ R) (hc : A.card = r+1) (good : A ∉ S.flaws R)
    (h : B ⊆ A) (c : B.card = r) : S.cost R B ≤ v := by
  by_contra! high
  have rich : B ∈ S.rich R := mem_filter.mpr ⟨mem_powersetCard.mpr ⟨h.trans ha,c⟩,high⟩
  obtain ⟨x,xa,xb⟩ := exists_mem_notMem_of_card_lt_card (show B.card < A.card by omega)
  have e : insert x B = A := eq_of_subset_of_card_le (insert_subset xa h)
    (by rw [card_insert_of_notMem xb,c,hc])
  exact good (mem_union_right _ (mem_biUnion.mpr ⟨B,rich,mem_image.mpr ⟨x,ha xa,e⟩⟩))

lemma full {T : Pt} (hc : B.card = r) (br : B ⊆ R) (ht : v+1 < T.card)
    (good : ∀ x ∈ T, x ∈ R ∧ x ∉ B ∧ insert x B ∉ S.flaws R) :
    (S.halo B (S.U \ R)).card = v ∧ ∃ x ∈ T, S.halo B (S.U \ R) ⊆ S.cl (insert x B) := by
  apply S.fan hc ht
  · intro x hx
    obtain ⟨xr,xb,go⟩ := good x hx
    have sz : (insert x B).card = r+1 := by rw [card_insert_of_notMem xb,hc]
    obtain ⟨ha,sub⟩ := S.fault_mem (insert_subset xr br) sz (fun h => go (mem_union_left _ h))
    exact ⟨xb,ha,S.outside ha sz hc (subset_insert _ _) sub⟩
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨xr,xb,go⟩ := good x hx
    exact S.face (insert_subset xr br) (by rw [card_insert_of_notMem xb,hc]) go (subset_insert _ _) hc

lemma every (pr : P ⊆ R) (hp : S.n ≤ p*P.card) (big : p*(2*(r+(v+1))+1) ≤ S.n)
    (dense : volume r p * (S.flaws R).card < S.n * S.n^r) :
    ∃ B ⊆ P, (S.halo B (S.U \ R)).card = v := by
  obtain ⟨B,bp,c,_,ht⟩ := S.select_base hp big dense
  exact ⟨B,bp,(S.full c (bp.trans pr) ht (fun _ hx =>
    ⟨pr (mem_sdiff.mp (mem_filter.mp hx).1).1,(mem_sdiff.mp (mem_filter.mp hx).1).2,
      (mem_filter.mp hx).2⟩)).1⟩

lemma transfer (hr : 1 ≤ r) (br : B ⊆ R) (c : B.card = r)
    (e : X = S.halo B (S.U \ R)) (sz : X.card = v)
    {x : ℕ} (xr : x ∈ R) (xb : x ∉ B) (go : insert x B ∉ S.flaws R)
    (inside : X ⊆ S.cl (insert x B)) : S.halo {x} (S.U \ R) ⊆ X := by
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < B.card by omega)
  let A := insert x B
  let C := A.erase y
  have ar : A ⊆ R := insert_subset xr br
  have ca : C ⊆ A := erase_subset _ _
  have ac : A.card = r+1 := by unfold A; rw [card_insert_of_notMem xb,c]
  have cc : C.card = r := by unfold C; rw [card_erase_of_mem (mem_insert_of_mem hy : y ∈ A),ac]; omega
  have hle : (S.halo C (S.U \ R)).card ≤ v := S.face ar ac go ca cc
  obtain ⟨ha,sub⟩ := S.fault_mem ar ac (fun h => go (mem_union_left _ h))
  have hx : X ⊆ S.halo C (S.U \ R) := by
    intro z hz
    have out := S.outside ha ac cc ca sub (inside hz)
    have zr := (mem_sdiff.mp (mem_filter.mp (show z ∈ S.halo B (S.U \ R) by rw [← e]; exact hz)).1).2
    exact (mem_union.mp out).resolve_left fun h => zr (ar h)
  have he := eq_of_subset_of_card_le hx (hle.trans sz.ge)
  rw [he]
  intro z hz
  obtain ⟨out,i,hi,h⟩ := mem_filter.mp hz
  have xy : x ≠ y := by grind
  exact mem_filter.mpr ⟨out,i,by simp [C,A,mem_singleton.mp hi,xy],h⟩
end Panurge.Scene


/- Gather -/
open Finset
namespace Panurge.Scene
variable {r u v : ℕ} (S : Scene r u v) {R B P X : Pt} {p : ℕ}

noncomputable def ex (R X : Pt) := R.filter fun y => ¬ S.halo {y} (S.U \ R) ⊆ X
noncomputable def side (R X : Pt) (z : ℕ) :=
  R.filter fun y => S.halo {y} (S.U \ R) ⊆ X ∧ y ∉ S.adj z

lemma gather (hr : 1 ≤ r) (hp : S.n ≤ p*R.card) (big : p*(2*(r+(v+1))+1) ≤ S.n)
    (dense : volume r p * (S.flaws R).card < S.n * S.n^r) :
    ∃ X ⊆ S.U \ R, X.card = v ∧ p*(S.ex R X).card ≤ 2*S.n := by
  obtain ⟨B,br,c,small,ht⟩ := S.select_base hp big dense
  let X := S.halo B (S.U \ R)
  have eq : X.card = v := (S.full c br ht (fun _ hx =>
    ⟨(mem_sdiff.mp (mem_filter.mp hx).1).1,(mem_sdiff.mp (mem_filter.mp hx).1).2,
      (mem_filter.mp hx).2⟩)).1
  refine ⟨X,filter_subset _ _,eq,?_⟩
  let T := (S.ex R X \ B).filter fun x => insert x B ∉ S.flaws R
  have bound : T.card ≤ v+1 := by
    by_contra! h
    obtain ⟨_,x,hx,sub⟩ := S.full c br h (fun _ hi =>
      ⟨(mem_filter.mp (mem_sdiff.mp (mem_filter.mp hi).1).1).1,
        (mem_sdiff.mp (mem_filter.mp hi).1).2,(mem_filter.mp hi).2⟩)
    obtain ⟨hs,go⟩ := mem_filter.mp hx
    obtain ⟨hx',xb⟩ := mem_sdiff.mp hs
    obtain ⟨xr,no⟩ := mem_filter.mp hx'
    exact no (S.transfer hr br c rfl eq xr xb go sub)
  have sub : S.ex R X ⊆ B ∪ extBad (S.flaws R) R B ∪ T := by
    intro x hx
    have xr := (mem_filter.mp hx).1
    unfold T extBad
    grind
  have g := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) bound))
  rw [c] at g
  have h := Nat.mul_le_mul_left p g
  rw [mul_add,mul_add] at h
  rw [mul_add,mul_left_comm p 2,mul_add] at big
  rw [mul_assoc] at small
  omega

lemma side_small (hp : X.card = v) (z : ℕ) (hz : z ∈ X)
    (big : p*(2*(r+(v+1))+1) ≤ S.n) (dense : volume r p * (S.flaws R).card < S.n * S.n^r) :
    p*(S.side R X z).card < S.n := by
  by_contra! bad
  obtain ⟨B,hb,c⟩ := S.every (show S.side R X z ⊆ R from filter_subset _ _) bad big dense
  have sub : S.halo B (S.U \ R) ⊆ X.erase z := by
    intro i hi
    obtain ⟨h,j,hj,ji⟩ := mem_filter.mp hi
    obtain ⟨_,s,n⟩ := mem_filter.mp (hb hj)
    have ne : i ≠ z := fun he => n (he ▸ ji)
    exact mem_erase.mpr ⟨ne,s (mem_filter.mpr ⟨h,j,mem_singleton_self _,ji⟩)⟩
  have := card_le_card sub
  have := card_erase_lt_of_mem hz
  omega

lemma collect (hr : 1 ≤ r) (ru : R ⊆ S.U) (hp : S.n ≤ p*R.card)
    (heavy : p*(S.n-R.card) ≤ S.n)
    (big : p*(2*(r+(v+1))+1) ≤ S.n)
    (dense : volume r p * (S.flaws R).card < S.n * S.n^r) :
    ∃ X ⊆ S.U, X.card = v ∧ p*(S.link (S.U \ X)).card ≤ (v+3)*S.n := by
  obtain ⟨X,xr,c,ex⟩ := S.gather hr hp big dense
  have xu := xr.trans sdiff_subset
  refine ⟨X,xu,c,?_⟩
  let Y := X.biUnion (S.side R X)
  have ey : p*Y.card ≤ v*S.n := by
    apply (Nat.mul_le_mul_left p (card_biUnion_le (s := X) (t := S.side R X))).trans
    rw [mul_sum]
    exact (simple_sum (I := X) (f := fun z => p*(S.side R X z).card)
      (b := S.n) (fun z hz => (S.side_small c z hz big dense).le)).trans (by rw [c])
  have sub : S.link (S.U \ X) ⊆ S.U \ R ∪ S.ex R X ∪ Y := by
    intro y hy
    obtain ⟨hu,z,hz,hp⟩ := mem_filter.mp hy
    obtain ⟨yu,yx⟩ := mem_sdiff.mp hu
    rw [Finset.sdiff_sdiff_eq_self xu] at hz
    by_cases yr : y ∈ R
    · by_cases h : S.halo {y} (S.U \ R) ⊆ X
      · exact mem_union_right _ (mem_biUnion.mpr ⟨z,hz,mem_filter.mpr
          ⟨yr,h,fun ha => (mem_filter.mp ha).2.2 hp⟩⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨yr,h⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨yu,yr⟩))
  have g := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) le_rfl))
  rw [card_sdiff_of_subset ru] at g
  have le := Nat.mul_le_mul_left p g
  rw [mul_add,mul_add] at le
  change _ ≤ p*(S.n-R.card) + p*(S.ex R X).card + p*Y.card at le
  rw [add_mul]
  omega
end Panurge.Scene


/- Finish -/
open Finset
namespace Panurge.Scene
variable {r u v : ℕ} (S : Scene r u v)

def scale (r v : ℕ) := 2*D2 r v*(v+4)+4
def mult (r v p : ℕ) := 2*volume r p*(v*r) + p
def cutoff (r v p : ℕ) := mult r v p * (v*(r+1)*C r*2)
def start (r v : ℕ) :=
  let p := scale r v
  let b := cutoff r v p
  2*volume r p*(F1 r v b + v*r)+1 + 4*(r+(v+1)) +
    p*(2*(r+(v+1))+1) + D3 r v + 2*v

lemma high (hr : 1 ≤ r) (p : ℕ) :
    mult r v p * (S.n-(S.light (cutoff r v p)).card) ≤ S.n := by
  let c := v*(r+1)*C r*2
  have hc : 0 < c := by
    have := S.positive
    unfold c C K
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos this (Nat.succ_pos _))
      (Nat.mul_pos (Nat.two_pow_pos _) (Nat.mul_pos (pow_pos (Nat.succ_pos _) _)
        (Nat.factorial_pos _)))) (by decide)
  have g := S.heavy_count hr (cutoff r v p)
  apply Nat.le_of_mul_le_mul_left _ hc
  unfold c
  rw [← mul_assoc,mul_comm (v*(r+1)*C r*2),mul_right_comm (v*(r+1)*C r) 2]
  exact g

lemma no_large (r2 : 2 ≤ r) (big : start r v ≤ S.k) : False := by
  let p := scale r v
  let b := cutoff r v p
  let R := S.light b
  have ru : R ⊆ S.U := filter_subset _ _
  have le : R.card ≤ S.n := card_le_card ru
  have room : S.n = S.k+(r+1)+v := S.room
  change 2*volume r p*(F1 r v b + v*r)+1 + 4*(r+(v+1)) +
    p*(2*(r+(v+1))+1) + D3 r v + 2*v ≤ S.k at big
  have h := S.high (by omega) p
  change (2*volume r p*(v*r)+p)*(S.n-R.card) ≤ S.n at h
  rw [add_mul] at h
  have p4 : 4 ≤ p := Nat.le_add_left _ _
  have heavy : p*(S.n-R.card) ≤ S.n := by omega
  have four := (Nat.mul_le_mul_right (S.n-R.card) p4).trans heavy
  have sz : 2*S.n ≤ 4*(R.card-(r+(v+1))) := by omega
  have hp : S.n ≤ p*R.card := by
    have := Nat.mul_le_mul_right R.card p4
    omega
  have dense : volume r p * (S.flaws R).card < S.n * S.n^r := by
    have g : volume r p*(F1 r v b+v*r*(S.n-R.card+1)) < S.n := by
      have eq : 2*(volume r p*(F1 r v b+v*r*(S.n-R.card+1))) =
          2*volume r p*(F1 r v b+v*r)+2*volume r p*(v*r)*(S.n-R.card) := by ring
      omega
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (S.flaw_bound (by omega) b sz))
    rw [← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right g (pow_pos S.pos _)
  have enough : p*(2*(r+(v+1))+1) ≤ S.n := by omega
  obtain ⟨X,xu,xc,hx⟩ := S.collect (by omega) ru hp heavy enough dense
  let T := S.U \ X
  have tc : T.card = S.k+(r+1) := by
    unfold T
    rw [card_sdiff_of_subset xu,xc,S.room]
    omega
  apply S.rounding tc sdiff_subset r2 _ (by omega)
  have np : p ≤ S.n := le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) enough
  have hmul : p*((S.link T).card+1) ≤ (v+4)*S.n := by
    change p*(S.link T).card ≤ _ at hx
    rw [mul_add,mul_one,show v+4 = v+3+1 by omega,add_mul,one_mul]
    omega
  have step : 2*D2 r v*(v+4) ≤ p := Nat.le_add_right _ _
  have cmp := (Nat.mul_le_mul_right ((S.link T).card+1) step).trans hmul
  have fin : 2*(D2 r v*((S.link T).card+1)) ≤ S.n := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos (v+3))
    exact (le_of_eq (by ring : (v+4)*(2*(D2 r v*((S.link T).card+1))) =
      2*D2 r v*(v+4)*((S.link T).card+1))).trans cmp
  omega

end Panurge.Scene


/- Theorem -/
open Finset
namespace Panurge

/-- Explicit sufficient onset. It is intended only to witness eventual equality. -/
def onset (d u : ℕ) := if d = 2 then 0 else
  2^(2^d+u)*d + ∑ v ∈ range (u+1), Scene.start (d-1) v

theorem higher (r u k : ℕ) (hr : 2 ≤ r) (hu : u ≤ r) (hk : onset (r+1) u ≤ k) :
    Works (2^(r+1)+u+1) k (H (k+(r+1)) (r+1)+u+1) := by
  simp only [onset,if_neg (show r+1 ≠ 2 by omega),Nat.add_sub_cancel] at hk
  have ht : 2^(r+1)+u < 2^(r+1+1) := by
    rw [pow_succ _ (r+1)]
    have h := Nat.lt_two_pow_self (n := r+1)
    omega
  apply force
  intro M
  rcases M.reduce_rank r (by omega) ht with h|⟨lt,bd⟩
  · omega
  let v := M.U.card - (k+(r+1))
  have hv : v ≤ u := by unfold v; omega
  have hs : Scene.start r v ≤ ∑ i ∈ range (u+1), Scene.start r i :=
    single_le_sum (f := Scene.start r) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (by omega : v < u+1))
  by_contra! bad
  let S : Scene r u v := {
    k := k
    m := M
    room := by unfold v; omega
    slack := hu
    positive := by unfold v; omega
    small := hv
    rank := fun _ ha => M.rank_le ht ha
    large := by rw [M.card_eq]; exact bad
  }
  exact S.no_large hr (show Scene.start r v ≤ k by omega)

/-- The complete threshold on finite union-closed families of finite sets of naturals.
The conclusion says the displayed value works and no smaller value works. -/
theorem exact_threshold (d u k : ℕ) (hd : 2 ≤ d) (hu : u < d) (hk : onset d u ≤ k) :
    IsLeast {s | Works (2^d+u+1) k s} (H (k+d) d+u+1) := by
  by_cases he : d = 2
  · subst d
    rcases (by omega : u = 0 ∨ u = 1) with rfl|rfl
    · exact five k
    · refine ⟨?_,fun _ h => lower (d := 2) (u := 1) h⟩
      rw [H_two]
      exact six_works k
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact ⟨higher r u k (by omega) (by omega) hk,fun _ h => lower (d := r+1) (u := u) h⟩

theorem eventual (d u : ℕ) (hd : 2 ≤ d) (hu : u < d) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, IsLeast {s | Works (2^d+u+1) k s}
      ((∑ i ∈ range (d+1), (k+d).choose i) + u + 1) :=
  ⟨onset d u,fun k hk => exact_threshold d u k hd hu hk⟩

end Panurge


/- Statement -/
open Finset

/-- Public-facing independent restatement. No mention of compressed systems. -/
def forcesCommon (c k s : ℕ) : Prop :=
  ∀ F : Finset (Finset ℕ), (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    s ≤ (F.filter fun A => k ≤ A.card).card →
    ∃ T ⊆ F, T.card = c ∧ ∃ K : Finset ℕ, k ≤ K.card ∧ ∀ A ∈ T, K ⊆ A

theorem panurge_main :
    (∀ d u : ℕ, 2 ≤ d → u < d → ∃ k₀ : ℕ, ∀ k ≥ k₀,
      IsLeast {s | forcesCommon (2^d+u+1) k s}
        ((∑ i ∈ range (d+1), (k+d).choose i)+u+1)) ∧
    (∀ u : ℕ, u < 2 → ∀ k : ℕ, IsLeast {s | forcesCommon (2^2+u+1) k s}
        ((∑ i ∈ range (2+1), (k+2).choose i)+u+1)) ∧
    (∀ k : ℕ, IsLeast {s | forcesCommon 6 k s} ((k^2+5*k)/2+6)) := by
  refine ⟨Panurge.eventual,?_,Panurge.six⟩
  intro u hu k
  exact Panurge.exact_threshold 2 u k le_rfl hu (by simp [Panurge.onset])

#print axioms panurge_main
