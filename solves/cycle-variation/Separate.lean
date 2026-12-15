import SignTest
namespace NestedCut.Four
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

namespace SDP
open Finset

variable {α : Type} [DecidableEq α]


variable [Fintype α]
open Node
def validThird (k : α → α → α) := ∀ i j, i ≠ j → i ≠ k i j ∧ j ≠ k i j
def pot (i : α) (z : α ⊕ Finset α) : ℝ :=
  if z = Sum.inl i then (1+t)/2 else 0

omit [Fintype α] in
lemma reversal {k : α → α → α} (hk : validThird k) (i j : α) (z : α ⊕ Finset α) :
    delta k (fun a => witness a z) i j = pot i z - pot j z := by
  by_cases h : i = j
  · subst j; simp [delta]
  obtain ⟨hi,hj⟩ := hk i j h
  have h1 : Good (i,j,k i j) := ⟨h,hi,hj⟩
  have h2 : Good (j,i,k i j) := ⟨Ne.symm h,hj,hi⟩
  unfold delta witness
  simp only [dif_pos h1, dif_pos h2]
  cases z with
  | inl x =>
    simp only [Sum.elim_inl,coord,endAt,atCenter,pot,node,Sum.inl.injEq,mem_insert,mem_singleton]
    by_cases hx : x = i
    · subst x; simp [h,hi]
    by_cases hy : x = j
    · subst x; simp [hx,hj]; ring
    simp [hx,hy]
  | inr u =>
    have he : (node (i,j,k i j) h1).supp = (node (j,i,k i j) h2).supp := by
      simp [node,supp,Finset.insert_comm]
    simp [extra,he,pot]

lemma contribution {k : α → α → α} (hk : validThird k) (r i j : α) :
    (∑ z, net (delta k (fun a => witness a z)) r i j) =
    if i = j then 0 else (1+t)^2/2 := by
  have h (z : α ⊕ Finset α) : net (delta k (fun a => witness a z)) r i j =
      (pot i z - pot j z)^2 := by unfold net; simp only [reversal hk]; ring
  simp only [h]
  by_cases he : i = j
  · subst j; simp
  have he' (z : α ⊕ Finset α) : (pot i z - pot j z)^2 =
      (if z = Sum.inl i then ((1+t)/2)^2 else 0) +
      (if z = Sum.inl j then ((1+t)/2)^2 else 0) := by
    unfold pot
    by_cases hx : z = Sum.inl i
    · simp [hx,he]
    simp [hx]
  simp [he',sum_add_distrib,he]
  ring

theorem vector_sum {k : α → α → α} (hk : validThird k) (r : α) :
    (∑ z, signSum k r (fun a => witness a z)) =
      Fintype.card α * ((Fintype.card α : ℝ) - 1) * (1+t)^2 / 2 := by
  unfold signSum
  rw [sum_comm]
  have hr (i : α) : (∑ z, ∑ j, net (delta k (fun a => witness a z)) r i j) =
      ((Fintype.card α : ℝ) - 1) * ((1+t)^2 / 2) := by
    rw [sum_comm]
    simp only [contribution hk]
    have hu (j : α) : (if i = j then (0:ℝ) else (1+t)^2 / 2) =
        (1+t)^2 / 2 - (if i = j then (1+t)^2 / 2 else 0) := by split <;> ring
    simp [hu]
    ring
  simp only [hr,sum_const,card_univ,nsmul_eq_mul]
  ring

theorem separates (hn : 15 ≤ Fintype.card α) {k : α → α → α} (hk : validThird k) (r : α) :
    (4+t) * ((Fintype.card α : ℝ)^2 / 2) <
      ∑ z, signSum k r (fun a => witness a z) := by
  rw [vector_sum hk]
  have hn' : (15:ℝ) ≤ Fintype.card α := by exact_mod_cast hn
  have ht : 18/13 < t := by nlinarith [t_pos,t_sq]
  have h : (4+t) * (Fintype.card α : ℝ) <
      ((Fintype.card α : ℝ) - 1) * (1+t)^2 := by
    have he : (1+t)^2 = 3+2*t := by linarith [t_sq]
    rw [he]
    nlinarith [mul_nonneg (sub_nonneg.mpr hn') (show 0 ≤ t-1 by linarith)]
  linarith only [mul_lt_mul_of_pos_left h (show (0:ℝ) < Fintype.card α by linarith)]

#print axioms vector_sum
#print axioms separates

end SDP

end
end NestedCut.Four
