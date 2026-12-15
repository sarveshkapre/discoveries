import FourthCost
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


variable (U : Bag → Bag) (V : Bag → Bag → Bag)
theorem extended_cost (ht : High 1 t) (h : ∀ s ∈ A, High 1 s ∧ s ≠ 0 ∧ Handled U s t) :
    ∑ s ∈ A, flow s t ≤ (257/512+2/9)*toll t := by
  let P := fun s => Safe s t
  let B := A.filter fun s => ¬P s
  let C := B.filter fun s => coeff s t ≠ 0
  have a := paid (A:=A.filter P) ht (by
    intro s m
    obtain ⟨k,g⟩ := Finset.mem_filter.mp m
    exact ⟨(h s k).1,(h s k).2.1,g⟩)
  have b : subclass t C := by
    intro s m
    obtain ⟨j,nz⟩ := Finset.mem_filter.mp m
    obtain ⟨k,q⟩ := Finset.mem_filter.mp j
    obtain ⟨hs,ne,_⟩ := h s k
    exact ⟨hs,ne,Finset.mem_filter.mpr ⟨mem_cone.mpr (reaches ne nz).1,nz,q⟩⟩
  have l := fits_cost (u:=U t) ht b (by
    intro s m
    obtain ⟨k,q⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp m).1
    exact (h s k).2.2.resolve_left q)
  have e : ∑ s ∈ C, flow s t = ∑ s ∈ B, flow s t := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro s m n
    have z : coeff s t = 0 := by_contra fun q => n (Finset.mem_filter.mpr ⟨m,q⟩)
    simp [flow,z]
  rw [e] at l
  unfold B at l
  rw [←Finset.sum_filter_add_sum_filter_not A P]
  linarith [toll_ok t]


def Charged (s t : Bag) := Safe s t ∨ (Fits (U t) s t ∨ ViaExchange V s t)

theorem full_control : Control (Charged U V) := by
  intro t A ht h
  let P := fun s => Handled U s t
  have l := extended_cost U (A:=A.filter P) ht (by
    intro s m
    obtain ⟨k,g⟩ := Finset.mem_filter.mp m
    exact ⟨(h s k).1,(h s k).2.1,g⟩)
  have r := bridge_cost V (A:=A.filter (fun s => ¬P s)) ht (by
    intro s m
    obtain ⟨k,n⟩ := Finset.mem_filter.mp m
    obtain ⟨hs,_,e⟩ := h s k
    refine ⟨hs,?_⟩
    unfold P Handled at n
    unfold Charged at e
    tauto)
  rw [←Finset.sum_filter_add_sum_filter_not A P]
  linarith [toll_ok t]

def outstanding (s : Bag) := (pending s).filter fun t => ¬(Fits (U t) s t ∨ ViaExchange V s t)

def remainder (s : Bag) := ∑ t ∈ outstanding U V s, piece s t

lemma exact_remainder : remainder U V = signed (Charged U V) := by
  funext s
  unfold remainder outstanding pending signed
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

theorem final_reduction : (∃ k, ListBound k) ↔ Polynomial (remainder U V) := by
  simp_rw [list_bound,exact_remainder]
  exact equivalent (Charged U V) (full_control U V)

theorem from_remainder (k : ℕ) (h : ∀ s : Bag, High 1 s → s ≠ 0 →
    |remainder U V s| ≤ (s.prod:ℝ)^k) : ListBound (7+k) := by
  rw [exact_remainder] at h
  apply (list_bound _).mpr
  intro s hs nz
  exact (le_add_of_nonneg_right (abs_nonneg _)).trans
    (transfer _ (full_control U V) k (fun s a b => Or.inr (h s a b)) hs nz)


theorem sufficient_separation
    (h : ∀ s t, High 1 s → s ≠ 0 → t ∈ pending s →
      Fits (U t) s t ∨ ViaExchange V s t) : ListBound 7 := by
  apply from_remainder U V 0
  intro s hs ne
  have z : outstanding U V s = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro t m
    obtain ⟨k,n⟩ := Finset.mem_filter.mp m
    exact n (h s t hs ne k)
  simp [remainder,z]

#print axioms full_control
#print axioms final_reduction
#print axioms from_remainder
#print axioms sufficient_separation
end Reverse

end
end FactorPoset.Filter
