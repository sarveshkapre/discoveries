import Reduction
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


/-- A sufficient absolute condition only on the still pending columns. -/
def RemainingCost := ∀ t : Bag, High 1 t → ∀ A : Finset Bag,
  (∀ s ∈ A, High 1 s ∧ s ≠ 0 ∧ t ∈ pending s) →
  ∑ s ∈ A, flow s t ≤ 127/512 * toll t

theorem all_control (h : RemainingCost) : Control (fun _ _ => True) := by
  intro t A ht g
  let P := fun s => Safe s t
  let B := A.filter fun s => ¬P s
  let C := B.filter fun s => coeff s t ≠ 0
  have a := paid (A:=A.filter P) ht (by
    intro s m
    obtain ⟨k,u⟩ := Finset.mem_filter.mp m
    exact ⟨(g s k).1,(g s k).2.1,u⟩)
  have b := h t ht C (by
    intro s m
    obtain ⟨j,nz⟩ := Finset.mem_filter.mp m
    obtain ⟨k,q⟩ := Finset.mem_filter.mp j
    obtain ⟨hs,ne,_⟩ := g s k
    exact ⟨hs,ne,Finset.mem_filter.mpr ⟨mem_cone.mpr (reaches ne nz).1,nz,q⟩⟩)
  have e : ∑ s ∈ C, flow s t = ∑ s ∈ B, flow s t := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro s m n
    have z : coeff s t = 0 := by_contra fun q => n (Finset.mem_filter.mpr ⟨m,q⟩)
    simp [flow,z]
  rw [e] at b
  unfold B at b
  rw [←Finset.sum_filter_add_sum_filter_not A P]
  linarith

theorem column_test (h : RemainingCost) : ListBound 7 := by
  apply (list_bound _).mpr
  intro s hs ne
  have z : ∀ y : Bag, High 1 y → y ≠ 0 →
      |mu y| ≤ (y.prod:ℝ)^0 ∨ |signed (fun _ _ => True) y| ≤ (y.prod:ℝ)^0 := by
    intro y _ _
    right
    simp [signed]
  have k := transfer _ (all_control h) 0 z hs ne
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans k

#print axioms column_test
end Reverse

end
end FactorPoset.Filter
