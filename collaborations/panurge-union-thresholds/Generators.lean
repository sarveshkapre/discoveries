import Closure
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
