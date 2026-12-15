import Mathlib

/-! Intersection counts used to select the seven-edge path with at
    most three losses per vertex at a split. -/
namespace SplitNeighbors
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem overlap (a b : Finset V) :
    a.card+b.card ≤ Fintype.card V + (a ∩ b).card := by
  have u := card_inter_add_card_union a b
  have v := card_le_univ (a ∪ b)
  omega

omit [Fintype V] in
theorem distinct_pair {a b : Finset V} (ha : 0 < a.card) (hb : 0 < b.card)
    (plus : 3 ≤ a.card+b.card) : ∃ x ∈ a, ∃ y ∈ b, x ≠ y := by
  obtain ⟨x,hx⟩ := card_pos.mp ha
  obtain ⟨y,hy⟩ := card_pos.mp hb
  by_cases h : 1 < a.card
  · have h' : 0 < (a.erase y).card := by
      by_cases q : y ∈ a
      · rw [card_erase_of_mem q]; omega
      · rwa [erase_eq_of_notMem q]
    obtain ⟨u,hu⟩ := card_pos.mp h'
    exact ⟨u,(mem_erase.mp hu).2,y,hy,(mem_erase.mp hu).1⟩
  have h' : 0 < (b.erase x).card := by
    by_cases q : x ∈ b
    · rw [card_erase_of_mem q]; omega
    · rwa [erase_eq_of_notMem q]
  obtain ⟨v,hv⟩ := card_pos.mp h'
  exact ⟨x,hx,v,(mem_erase.mp hv).2,Ne.symm (mem_erase.mp hv).1⟩

theorem connect (x a b : Finset V) (h : Fintype.card V = 7)
    (hx : 4 ≤ x.card) (ha : 4 ≤ a.card) (hb : 4 ≤ b.card)
    (big : 13 ≤ x.card+a.card+b.card) :
    ∃ p ∈ x ∩ a, ∃ q ∈ a ∩ b, p ≠ q := by
  have e := overlap x a
  have f := overlap a b
  exact distinct_pair (by omega) (by omega) (by omega)

theorem close_path (y z used : Finset V) (h : Fintype.card V = 8)
    (hz : 5 ≤ z.card) (budget : (y ∩ used).card+4 ≤ y.card) :
    ∃ u ∈ y ∩ z, u ∉ used := by
  by_contra! he
  have sub : y ∩ z ⊆ y ∩ used := fun v hv => mem_inter.mpr ⟨(mem_inter.mp hv).1, he v hv⟩
  have t := card_le_card sub
  have w := overlap y z
  omega

theorem totals : 4*9*(9^2+2*9*(2^8+8*2^7-9)) = (826524 : ℕ) ∧
    45^4 = (4100625 : ℕ) := by decide

#print axioms overlap
#print axioms distinct_pair
#print axioms connect
#print axioms close_path
#print axioms totals
end SplitNeighbors
