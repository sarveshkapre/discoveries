import Mathlib

/-! Abstract palette cost after the pancyclicity reduction.
    Long steps and maximal small orders each need a different color.
    The remaining steps may choose any containing maximal order. -/
namespace DistanceColors

variable {L D M C : Type*}

/-- L indexes the compulsory singleton steps, M the maximal orders,
    D all short steps. The eligibility relation is divisibility of orders. -/
def feasible (fits : D → M → Prop) (left : L → C) (right : D → C) :=
  Function.Injective left ∧ (∀ i j, left i ≠ right j) ∧
  ∀ c, (∃ j, right j = c) → ∃ m, ∀ j, right j = c → fits j m

theorem required {fits : D → M → Prop} (test : M → D)
    (forced : ∀ u v, fits (test u) v → u = v) {left : L → C} {right : D → C}
    (h : feasible fits left right) :
    Function.Injective (Sum.elim left (right ∘ test)) := by
  intro a b e
  cases a with
  | inl i =>
    cases b with
    | inl j => exact congrArg Sum.inl (h.1 e)
    | inr j => exact (h.2.1 i (test j) e).elim
  | inr i =>
    cases b with
    | inl j => exact (h.2.1 j (test i) e.symm).elim
    | inr j =>
      have same : right (test i) = right (test j) := e
      obtain ⟨m,hm⟩ := h.2.2 _ ⟨test i,rfl⟩
      exact congrArg Sum.inr ((forced _ m (hm _ rfl)).trans (forced _ m (hm _ same.symm)).symm)

theorem attainable {fits : D → M → Prop} (choose : D → M)
    (ok : ∀ j, fits j (choose j)) {f : L ⊕ M → C} (hf : Function.Injective f) :
    feasible fits (fun i => f (.inl i)) (fun j => f (.inr (choose j))) := by
  refine ⟨fun i j h => Sum.inl.inj (hf h),?_,?_⟩
  · intro i j h; cases hf h
  · rintro _ ⟨j,rfl⟩
    refine ⟨choose j,?_⟩
    intro t he
    have same : choose t = choose j := Sum.inr.inj (hf he)
    rw [← same]
    exact ok t

theorem minimum [Fintype L] [Fintype M] [Fintype C] {fits : D → M → Prop}
    (test : M → D) (forced : ∀ u v, fits (test u) v → u = v)
    (cover : ∀ j, ∃ m, fits j m) :
    (∃ (left : L → C) (right : D → C), feasible fits left right) ↔
      Fintype.card L + Fintype.card M ≤ Fintype.card C := by
  constructor
  · rintro ⟨left,right,h⟩
    simpa only [Fintype.card_sum] using
      Fintype.card_le_of_injective _ (required test forced h)
  · intro bound
    rw [← Fintype.card_sum] at bound
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le bound
    choose g hg using cover
    exact ⟨_,_,attainable g hg f.injective⟩

theorem optimal {fits : D → M → Prop} (test : M → D)
    (forced : ∀ u v, fits (test u) v → u = v) {left : L → C} {right : D → C}
    (h : feasible fits left right)
    (onto : Function.Surjective (Sum.elim left (right ∘ test))) (i : D) :
    ∃! m, right i = right (test m) ∧ fits i m := by
  obtain ⟨a,ha⟩ := onto (right i)
  cases a with
  | inl z => exact (h.2.1 z i ha).elim
  | inr m =>
    have e : right i = right (test m) := ha.symm
    obtain ⟨b,hb⟩ := h.2.2 _ ⟨i,rfl⟩
    have eq := forced m b (hb _ e.symm)
    refine ⟨m,⟨e,by rw [eq]; exact hb _ rfl⟩,?_⟩
    intro j hj
    exact (forced j b (hb _ hj.1.symm)).trans eq.symm

#print axioms required
#print axioms attainable
#print axioms minimum
#print axioms optimal
end DistanceColors
