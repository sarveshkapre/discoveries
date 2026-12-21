import Mathlib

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

#print axioms six_upper
end System
end Panurge
