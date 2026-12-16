import Mathlib

/-!
# Seven-choice meet-in-the-middle completeness

The cardinality-13 certificate enumerates a seven-element suffix completion by
joining a three-element mask to a disjoint four-element mask with complementary
additive residue keys. This file proves the representation theorem behind that
join: every seven-element finset admits such a disjoint `3+4` partition, and
every additive target attained by the seven-set is therefore attained by one
of the enumerated complementary pairs.
-/

open scoped BigOperators

namespace Erdos307SevenChoice

variable {α : Type*} [DecidableEq α]

/-- Every seven-element finite set splits into a three-set and its disjoint
four-element complement. -/
theorem exists_three_four_partition
    (completion : Finset α) (completionCard : completion.card = 7) :
    ∃ left right : Finset α,
      left ⊆ completion ∧
      right ⊆ completion ∧
      left.card = 3 ∧
      right.card = 4 ∧
      Disjoint left right ∧
      left ∪ right = completion := by
  obtain ⟨left, leftSubset, leftCard⟩ :=
    Finset.exists_subset_card_eq
      (s := completion) (n := 3) (by omega)
  let right := completion \ left
  have rightSubset : right ⊆ completion := by
    exact Finset.sdiff_subset
  have rightCard : right.card = 4 := by
    simp only [right, Finset.card_sdiff_of_subset leftSubset,
      completionCard, leftCard]
  have disjoint : Disjoint left right := by
    exact Finset.disjoint_sdiff
  have unionEq : left ∪ right = completion := by
    exact Finset.union_sdiff_of_subset leftSubset
  exact ⟨left, right, leftSubset, rightSubset, leftCard, rightCard,
    disjoint, unionEq⟩

/-- Additive meet-in-the-middle completeness: a seven-set attaining `target`
has a disjoint `3+4` representation whose two keys add to `target`. -/
theorem exists_three_four_sum_join
    {M : Type*} [AddCommMonoid M]
    (weight : α → M) (completion : Finset α) (target : M)
    (completionCard : completion.card = 7)
    (completionSum : (∑ value ∈ completion, weight value) = target) :
    ∃ left right : Finset α,
      left ⊆ completion ∧
      right ⊆ completion ∧
      left.card = 3 ∧
      right.card = 4 ∧
      Disjoint left right ∧
      left ∪ right = completion ∧
      (∑ value ∈ left, weight value) +
          (∑ value ∈ right, weight value) =
        target := by
  obtain ⟨left, right, leftSubset, rightSubset, leftCard, rightCard,
    disjoint, unionEq⟩ :=
    exists_three_four_partition completion completionCard
  refine ⟨left, right, leftSubset, rightSubset, leftCard, rightCard,
    disjoint, unionEq, ?_⟩
  rw [← Finset.sum_union disjoint, unionEq]
  exact completionSum

end Erdos307SevenChoice
