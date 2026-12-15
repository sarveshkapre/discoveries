import Discount
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


variable (U : Bag → Bag)

def unresolved (s : Bag) := (pending s).filter fun t => ¬Fits (U t) s t

def rest (s : Bag) := ∑ t ∈ unresolved U s, piece s t

lemma rest_eq : rest U = signed (Handled U) := by
  funext s
  unfold rest unresolved pending signed
  rw [Finset.filter_filter]
  apply Finset.sum_subset (by
    intro t m
    obtain ⟨k,⟨_,a⟩,b⟩ := Finset.mem_filter.mp m
    exact Finset.mem_filter.mpr ⟨k,not_or.mpr ⟨a,b⟩⟩)
  intro t m n
  obtain ⟨k,d⟩ := Finset.mem_filter.mp m
  obtain ⟨a,b⟩ := not_or.mp d
  have z : coeff s t = 0 := by_contra fun g => n (Finset.mem_filter.mpr ⟨k,⟨g,a⟩,b⟩)
  simp [piece,z]

theorem refined_reduction : (∃ k, ListBound k) ↔ Polynomial (rest U) := by
  simp_rw [list_bound,rest_eq]
  exact equivalent (Handled U) (expanded_control U)

theorem refined_bound (k : ℕ) (h : ∀ s : Bag, High 1 s → s ≠ 0 →
    |rest U s| ≤ (s.prod:ℝ)^k) : ListBound (7+k) := by
  rw [rest_eq] at h
  apply (list_bound _).mpr
  intro s hs nz
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans
    (transfer _ (expanded_control U) k (fun s a b => Or.inr (h s a b)) hs nz)

/-- In a single column, the chosen common part must be the same
for all terms. It may vary freely from one output to the next. -/
theorem common_part_test (h : ∀ t : Bag, ∃ u : Bag,
    ∀ s : Bag, High 1 s → s ≠ 0 → t ∈ pending s → Fits u s t) : ListBound 7 := by
  choose V hv using h
  apply refined_bound V 0
  intro s hs ne
  have z : unresolved V s = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro t m
    obtain ⟨k,n⟩ := Finset.mem_filter.mp m
    exact n (hv t s hs ne k)
  simp [rest,z]

theorem large_required (m : t ∈ unresolved (fun _ => 0) s) :
    2 * (2:ℝ)^(card s-card t) < |(coeff s t:ℝ)| * (3/2:ℝ)^(composites t).card := by
  simpa [Fits,spread] using (Finset.mem_filter.mp m).2

#print axioms refined_reduction
#print axioms refined_bound
#print axioms common_part_test
#print axioms large_required
end Reverse

end
end FactorPoset.Filter
