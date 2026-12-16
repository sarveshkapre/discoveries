import Counts
namespace NestedCut.Four
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

namespace SDP
open Finset

variable {α : Type} [DecidableEq α]


variable {β : Type} [Fintype β]
variable (v : Word α → β → ℝ) {L : ℝ}

omit [DecidableEq α] in
lemma pair_le (hv : Feasible v L) {a b : Word α} (ha : Good a) (hb : Good b) :
    dot (v a) (v b) ≤ L := by
  have h := hv.path a a b ha ha hb
  rw [hv.unit a ha,dot_symm (v b)] at h
  linarith

omit [DecidableEq α] in
lemma diagonal (hv : Feasible v L) {i j k : α} (h : Good (i,j,k)) :
    term v (i,j,k,k) ≤ (2+s)^2 * L := by
  have h1 : Good (k,i,j) := ⟨h.2.1.symm,h.2.2.symm,h.1⟩
  have h2 : Good (i,k,j) := ⟨h.2.1,h.1,h.2.2.symm⟩
  rw [expand_one]
  simp only [A,B,V,T,Y,Z,hv.unit _ h,hv.unit _ h1,hv.unit _ h2]
  have h3 := mul_le_mul_of_nonneg_left (pair_le v hv h h2) s_pos.le
  have h4 := mul_le_mul_of_nonneg_left (pair_le v hv h1 h2) s_pos.le
  have h5 := mul_le_mul_of_nonneg_left (pair_le v hv h2 h) s_pos.le
  have h6 := mul_le_mul_of_nonneg_left (pair_le v hv h2 h1) s_pos.le
  linarith only [pair_le v hv h h1, pair_le v hv h1 h, h3,h4,h5,h6]

variable [Fintype α]

omit [DecidableEq α] in
lemma square (u : α → β → ℝ) : 0 ≤ ∑ k, ∑ l, dot (u k) (u l) := by
  have h : (∑ k, ∑ l, dot (u k) (u l)) = ∑ i, (∑ k, u k i)^2 := by
    simp only [dot,sq, sum_mul]
    simp only [mul_sum]
    rw [sum_comm (f:=fun i k => ∑ l, u k i * u l i)]
    apply sum_congr rfl
    intro k _
    exact sum_comm
  rw [h]
  exact sum_nonneg fun _ _ => sq_nonneg _

lemma slice (hv : Feasible v L) (i j : α) :
    -(∑ k : α, if Good (i,j,k) then (1:ℝ) else 0) * ((2+s)^2 * L) ≤
    ∑ k : α, ∑ l : α, if Distinct (i,j,k,l) then term v (i,j,k,l) else 0 := by
  let u := fun k : α => if Good (i,j,k) then g v (i,j,k) else (0:β → ℝ)
  rw [neg_mul,neg_le_iff_add_nonneg, sum_mul,← sum_add_distrib]
  refine (square u).trans (sum_le_sum fun k _ => ?_)
  have he (l : α) :
      dot (u k) (u l) =
        (if Distinct (i,j,k,l) then term v (i,j,k,l) else 0) +
        (if k = l then (if Good (i,j,k) then term v (i,j,k,k) else 0) else 0) := by
    by_cases hj : k = l
    · subst l
      by_cases hh : Good (i,j,k) <;> simp [u,hh,Distinct,term,A,B,dot]
    · have hi : Distinct (i,j,k,l) ↔ Good (i,j,k) ∧ Good (i,j,l) := by
        simp [Distinct,Good,hj]; tauto
      by_cases hk : Good (i,j,k) <;> by_cases hl : Good (i,j,l) <;>
        simp [hi,hj,hk,hl,u,term,A,B,dot]
  simp only [he, sum_add_distrib,sum_ite_eq, mem_univ, if_true]
  by_cases hg : Good (i,j,k)
  · simp [hg, diagonal v hv hg]
  · simp [hg]

lemma bottom (hv : Feasible v L) :
    -(triples α) * ((2+s)^2 * L) ≤ tot (term v) := by
  unfold triples tot
  simp only [Fintype.sum_prod_type,← sum_neg_distrib, sum_mul]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  simpa only [← sum_neg_distrib, sum_mul] using slice v hv i j

end SDP

end
end NestedCut.Four
