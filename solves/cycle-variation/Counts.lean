import VectorSum
import Mathlib.Data.Fintype.EquivFin
namespace NestedCut.Four
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

namespace SDP
open Finset

variable {α : Type} [DecidableEq α]


variable [Fintype α]
def triples (α : Type) [DecidableEq α] [Fintype α] : ℝ :=
  ∑ i : α, ∑ j : α, ∑ k : α, if Good (i,j,k) then (1:ℝ) else 0

lemma fiber {i j k : α} (hg : Good (i,j,k)) :
    (∑ l : α, if Distinct (i,j,k,l) then (1:ℝ) else 0) = Fintype.card α - (3:ℝ) := by
  let a := node (i,j,k) hg
  have he : (univ.filter (fun l => Distinct (i,j,k,l))) = univ \ a.supp := by
    ext l
    simp [Distinct,hg,a,Node.supp,node,ne_comm]
    tauto
  have ht : 3 ≤ Fintype.card α := by rw [← a.supp_card]; exact card_le_univ _
  rw [sum_boole, he, card_sdiff_of_subset (subset_univ _), card_univ, a.supp_card,
    Nat.cast_sub ht]
  norm_num

lemma factor : count α = triples α * (Fintype.card α - (3:ℝ)) := by
  unfold count tot triples
  simp only [Fintype.sum_prod_type,sum_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  by_cases hg : Good (i,j,k)
  · rw [if_pos hg,one_mul,fiber hg]
  · simp [Distinct,hg]

lemma count_pos (hn : 4 ≤ Fintype.card α) : 0 < count α := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin 4) ≤ Fintype.card α
    from by simpa using hn)
  have hd : Distinct (f 0,f 1,f 2,f 3) := by
    simp [Distinct,Good,f.injective.eq_iff]
  unfold count tot
  exact sum_pos' (fun _ _ => by split <;> norm_num)
    ⟨(f 0,f 1,f 2,f 3),mem_univ _, by rw [if_pos hd]; norm_num⟩

end SDP

end
end NestedCut.Four
