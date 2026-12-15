import PairCompletion

namespace Thirteen

abbrev ListOfBlocks := Finset Block

def pairs (p : ListOfBlocks) := p.biUnion fun e => e.powersetCard 2

def leftOver (p : ListOfBlocks) := (Finset.univ : Block).powersetCard 2 \ pairs p

theorem pair_count {p : ListOfBlocks} (lh : Linear (p : Family)) :
    (pairs p).card = ∑ e ∈ p, e.card.choose 2 := by
  have hd : (p : Set Block).PairwiseDisjoint fun e => e.powersetCard 2 := by
    intro e he f hf ne
    rw [Function.onFun, Finset.disjoint_left]
    intro a ha hb
    obtain ⟨se,h⟩ := Finset.mem_powersetCard.mp ha
    have sf := (Finset.mem_powersetCard.mp hb).1
    obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp h
    have hu : u ∈ ({u,v} : Block) := by simp
    have hv : v ∈ ({u,v} : Block) := by simp
    exact ne (lh e he f hf u (se hu) (sf hu) v (se hv) (sf hv) huv)
  unfold pairs
  rw [Finset.card_biUnion hd]
  simp only [Finset.card_powersetCard]

theorem left_iff {p : ListOfBlocks} {e : Block} :
    e ∈ leftOver p ↔ uncovered (p : Family) e := by
  simp [leftOver, pairs,Finset.mem_powersetCard,uncovered]
  grind

theorem incidence {p : ListOfBlocks} (lh : Linear (p : Family)) :
    (leftOver p).card + ∑ e ∈ p, e.card.choose 2 = 78 := by
  have h : pairs p ⊆ (Finset.univ : Block).powersetCard 2 := by
    intro a ha
    obtain ⟨_,_,he⟩ := Finset.mem_biUnion.mp ha
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,(Finset.mem_powersetCard.mp he).2⟩
  rw [← pair_count lh, leftOver, Finset.card_sdiff_add_card_eq_card h,Finset.card_powersetCard]
  norm_num [Point,Nat.choose]

theorem all_blocks {p : ListOfBlocks} (h : admissible (p : Family)) :
    ((p ∪ leftOver p : ListOfBlocks) : Family) = completed p ∧
    (p ∪ leftOver p).card + ∑ e ∈ p, (e.card.choose 2 - 1) = 78 := by
  constructor
  · ext e
    simp [left_iff,completed]
  have hd : Disjoint p (leftOver p) := by
    rw [Finset.disjoint_left]
    exact fun e he hu => (left_iff.mp hu).2 e he Finset.Subset.rfl
  have hc : p.card + (∑ e ∈ p, (e.card.choose 2 - 1)) = ∑ e ∈ p, e.card.choose 2 := by
    rw [Finset.card_eq_sum_ones p,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e he
    have ht := Nat.choose_pos (show 2 ≤ e.card by linarith [h.2 e he])
    omega
  rw [Finset.card_union_of_disjoint hd]
  have := incidence h.1
  omega

theorem at_most {p : ListOfBlocks} (h : admissible (p : Family)) : p.card ≤ 26 := by
  have h₁ : 3*p.card ≤ ∑ e ∈ p, e.card.choose 2 := by
    calc
      _ = ∑ _ ∈ p, 3 := by simp [mul_comm]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro e he
        exact Nat.choose_le_choose 2 (h.2 e he)
  have := incidence h.1
  omega

end Thirteen
#print axioms Thirteen.incidence
#print axioms Thirteen.all_blocks
#print axioms Thirteen.at_most
