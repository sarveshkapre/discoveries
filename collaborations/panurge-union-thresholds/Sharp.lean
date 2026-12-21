import Columns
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
