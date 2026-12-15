import Slack
namespace NestedCut.Four
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

namespace SDP
open Finset

variable {α : Type} [DecidableEq α]


open Node
variable [Fintype α]

def privatePart (a z : Word α) : ℝ := if z = a then 1/2 else 0
def modified (a : Word α) : (α ⊕ Finset α) ⊕ Word α → ℝ :=
  Sum.elim (Sum.elim (fun i => witness a (.inl i))
    (fun S => if S = insert a.2.1 {a.1,a.2.2} then Real.sqrt (t-1/4) else 0)) (privatePart a)

lemma change_ip {a b : Word α} (ha : Good a) (hb : Good b) :
    dot (modified a) (modified b) =
      (node a ha).K (node b hb) -
      (if (node a ha).supp = (node b hb).supp then 1/4 else 0) +
      (if a = b then 1/4 else 0) := by
  have h : 0 ≤ t - 1/4 := by linarith [t_lo]
  rw [Node.gram,Node.extra_dot]
  unfold dot modified
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,witness,dif_pos ha,dif_pos hb]
  have hj : (∑ z, privatePart a z * privatePart b z) = if a=b then (1:ℝ)/4 else 0 := by
    simp [privatePart,ite_mul,mul_ite,eq_comm (a:=b)]; split <;> norm_num
  rw [hj]
  let x := (node a ha).supp
  let y := (node b hb).supp
  have hs :
      (∑ S, (if S = x then Real.sqrt (t-1/4) else 0) *
        (if S = y then Real.sqrt (t-1/4) else 0)) = if x = y then t-1/4 else 0 := by
    simp [ite_mul,mul_ite,Real.mul_self_sqrt (show 0 ≤ t - (4:ℝ)⁻¹ by simpa using h),eq_comm (a:=y)]
  change (∑ i, (node a ha).coord i * (node b hb).coord i) +
    (∑ S, (if S = x then Real.sqrt (t-1/4) else 0) *
      (if S = y then Real.sqrt (t-1/4) else 0)) + _ = _
  rw [hs]
  unfold x y
  split_ifs <;> ring

lemma modified_diag {a : Word α} (ha : Good a) :
    dot (modified a) (modified a) = 4+t := by
  rw [change_ip ha ha,Node.diag,if_pos rfl,if_pos rfl]; ring

lemma modified_path {a b c : Word α} (ha : Good a) (hb : Good b) (hc : Good c) :
    dot (modified a) (modified c) + dot (modified c) (modified b) ≤
      4+t + dot (modified a) (modified b) := by
  by_cases hx : a = c
  · subst c; rw [modified_diag ha]
  by_cases hy : c = b
  · subst c; rw [modified_diag hb,add_comm]
  rw [change_ip ha hc,change_ip hc hb,change_ip ha hb,if_neg hx,if_neg hy]
  have ht := triangle (node a ha) (node b hb) (node c hc)
  by_cases hs : (node a ha).supp = (node b hb).supp
  · by_cases hu : (node a ha).supp = (node c hc).supp
    · rw [if_pos hu,if_pos hs]; split_ifs <;> linarith
    have hh := slack (node a ha) (node b hb) (node c hc) hs hu
    rw [if_pos hs]; split_ifs <;> linarith
  rw [if_neg hs]; split_ifs <;> linarith

theorem modified_feasible : Feasible (modified (α:=α)) (4+t) where
  pos := by linarith [t_pos]
  unit := fun _ => modified_diag
  path := fun _ _ _ => modified_path
  perim := by
    intro a b c ha hb hc
    have h (x y : Word α) (hx : Good x) (hy : Good y) :
        (node x hx).K (node y hy) - 1/4 ≤ dot (modified x) (modified y) := by
      rw [change_ip hx hy]; split_ifs <;> linarith
    linarith only [margin (node a ha) (node b hb) (node c hc),
      h a b ha hb,h b c hb hc,h c a hc ha]

lemma unchanged {i j k l : α} (h : Distinct (i,j,k,l)) :
    dot (modified (i,j,k)) (modified (j,k,l)) =
    dot (witness (i,j,k)) (witness (j,k,l)) := by
  obtain ⟨⟨hij,hik,hjk⟩,hil,hjl,hkl⟩ := h
  dsimp at *
  have h1 : Good (i,j,k) := ⟨hij,hik,hjk⟩
  have h2 : Good (j,k,l) := ⟨hjk,hjl,hkl⟩
  have he : (node (i,j,k) h1).supp ≠ (node (j,k,l) h2).supp := by
    intro he
    have hi : i ∈ (node (i,j,k) h1).supp := by simp [node,supp]
    rw [he] at hi
    simp [node,supp,hij,hik,hil] at hi
  rw [change_ip h1 h2,witness_ip h1 h2,if_neg he]
  simp [hij]

theorem modified_score (hn : 4 ≤ Fintype.card α) :
    score (modified (α:=α)) (4+t) = bound := by
  have he : ip (modified (α:=α)) A D = ip (witness (α:=α)) A D := by
    unfold ip tot
    apply sum_congr rfl
    rintro ⟨i,j,k,l⟩ _
    split
    · exact unchanged (by assumption)
    · rfl
  unfold score
  rw [he]
  exact witness_value hn
#print axioms modified_feasible
#print axioms modified_score

end SDP

end
end NestedCut.Four
