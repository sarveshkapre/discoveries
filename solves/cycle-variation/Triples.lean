import Upper
namespace NestedCut.Four
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

namespace SDP
open Finset

variable {α : Type} [DecidableEq α]


/-- A vertex with its two outside letters unordered. -/
@[ext] structure Node (α : Type) where
  mid : α
  ends : Finset α
  size : ends.card = 2
  out : mid ∉ ends
  deriving DecidableEq

namespace Node
variable (a b c : Node α)
def supp := insert a.mid a.ends
def ov := (a.ends ∩ b.ends).card
def hit : ℕ := if a.mid ∈ b.ends then 1 else 0
def mixNum := min (a.hit b + b.hit a) (2 - a.ov b)
def t := Real.sqrt 2

lemma ov_le : a.ov b ≤ 2 :=
  (card_le_card inter_subset_left).trans_eq a.size

lemma ov_comm : a.ov b = b.ov a := by simp [ov,inter_comm]
lemma mix_comm : a.mixNum b = b.mixNum a := by rw [mixNum, mixNum, ov_comm, Nat.add_comm]

lemma ov_two : a.ov b = 2 ↔ a.ends = b.ends := by
  constructor
  · intro h
    have ha : a.ends ∩ b.ends = a.ends :=
      eq_of_subset_of_card_le inter_subset_left (by rw [a.size]; exact h.ge)
    have hb : a.ends ∩ b.ends = b.ends :=
      eq_of_subset_of_card_le inter_subset_right (by rw [b.size]; exact h.ge)
    exact ha.symm.trans hb
  · intro h
    simp [ov,h,b.size]

lemma ov_path : a.ov c + c.ov b ≤ 2 + a.ov b := by
  have h := card_union_add_card_inter (a.ends ∩ c.ends) (c.ends ∩ b.ends)
  have hu : (a.ends ∩ c.ends) ∪ (c.ends ∩ b.ends) ⊆ c.ends := by
    intro x; simp; tauto
  have hi : (a.ends ∩ c.ends) ∩ (c.ends ∩ b.ends) ⊆ a.ends ∩ b.ends := by
    intro x; simp; tauto
  unfold ov
  rw [← h, ← c.size]
  exact Nat.add_le_add (card_le_card hu) (card_le_card hi)

lemma hit_le : a.hit b ≤ 1 := by unfold hit; split <;> decide

lemma hit_mix : a.hit b ≤ a.mixNum b := by
  have ho := a.ov_le b
  by_cases he : a.ov b = 2
  · have h : a.hit b = 0 := by simp [hit, ← (a.ov_two b).mp he, a.out]
    rw [h]; exact Nat.zero_le _
  · have := a.hit_le b
    unfold mixNum
    omega

lemma cap : a.ov b + a.mixNum b ≤ 2 := by
  have := a.ov_le b
  unfold mixNum
  omega

lemma nohit (h : a.mid = b.mid) : a.mixNum b = 0 := by
  have h1 : a.hit b = 0 := by simp [hit,h,b.out]
  have h2 : b.hit a = 0 := by simp [hit,← h,a.out]
  simp [mixNum,h1,h2]

lemma shared : a.hit b + a.hit c ≤ 1 + b.ov c := by
  by_cases h : a.mid ∈ b.ends ∧ a.mid ∈ c.ends
  · have ho : 1 ≤ b.ov c := one_le_card.mpr ⟨a.mid,mem_inter.mpr h⟩
    have := a.hit_le b
    have := a.hit_le c
    omega
  · unfold hit
    split_ifs <;> simp_all

lemma supp_card : a.supp.card = 3 := by simp [supp,a.out,a.size]

lemma supp_of_hits (h : a.hit b + b.hit a = 2) (ho : 1 ≤ a.ov b) :
    a.supp = b.supp := by
  have ha : a.mid ∈ b.ends := by
    by_contra hn
    have := b.hit_le a
    simp [hit,hn] at h
    split at h <;> omega
  have hb : b.mid ∈ a.ends := by
    by_contra hn
    simp [hit,hn] at h
    split at h <;> omega
  have hu : (a.ends ∪ b.ends).card ≤ 3 := by
    have := card_union_add_card_inter a.ends b.ends
    unfold ov at ho
    rw [a.size,b.size] at this
    omega
  have hx : a.supp ⊆ a.ends ∪ b.ends :=
    insert_subset (mem_union_right _ ha) subset_union_left
  have hy : b.supp ⊆ a.ends ∪ b.ends :=
    insert_subset (mem_union_left _ hb) subset_union_right
  exact (eq_of_subset_of_card_le hx (hu.trans_eq a.supp_card.symm)).trans
    (eq_of_subset_of_card_le hy (hu.trans_eq b.supp_card.symm)).symm

lemma same (h : a.supp = b.supp) (hm : a.mid = b.mid) : a = b := by
  apply Node.ext hm
  have h1 : a.supp.erase a.mid = a.ends := erase_insert a.out
  have h2 : b.supp.erase b.mid = b.ends := erase_insert b.out
  rw [← h1, h, hm, h2]

lemma same_diff (h : a.supp = b.supp) (hm : a.mid ≠ b.mid) :
    a.hit b = 1 ∧ b.hit a = 1 ∧ a.ov b = 1 := by
  have ha : a.mid ∈ b.supp := h ▸ mem_insert_self _ _
  have hb : b.mid ∈ a.supp := h.symm ▸ mem_insert_self _ _
  simp [supp,hm,Ne.symm hm] at ha hb
  have hx : a.ends ∪ b.ends ⊆ b.supp :=
    union_subset (h ▸ (show a.ends ⊆ a.supp from subset_insert _ _)) (subset_insert _ _)
  have hy : b.supp ⊆ a.ends ∪ b.ends := insert_subset (mem_union_left _ hb) subset_union_right
  have hu := card_union_add_card_inter a.ends b.ends
  rw [Subset.antisymm hx hy,b.supp_card,a.size,b.size] at hu
  exact ⟨if_pos ha,if_pos hb,by unfold ov; omega⟩

end Node

end SDP

end
end NestedCut.Four
