import Shared
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


def Fits (u s t : Bag) := u ≤ t ∧ u ≤ s ∧
    |(coeff s t:ℝ)| * spread (t-u) ≤ 2 * 2^(card s-card t)

theorem fits_cost (ht : High 1 t) (h : subclass t A)
    (ok : ∀ s ∈ A, Fits u s t) : ∑ s ∈ A, flow s t ≤ 2/9 * toll t := by
  rcases A.eq_empty_or_nonempty with rfl|⟨x,m⟩
  · rw [Finset.sum_empty];exact mul_nonneg (by norm_num) (toll_ok _)
  have L := shared ht h (ok x m).1 (fun s k => (ok s k).2.1)
  have p : 0 < spread (t-u) := by unfold spread;positivity
  apply le_of_mul_le_mul_right _ p
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ s ∈ A, load s * 2 / 2^card t := by
      apply Finset.sum_le_sum
      intro s k
      have le := up_card (mem_cone.mp (Finset.mem_filter.mp (h s k).2.2).1)
      rw [flow,mul_assoc]
      apply le_trans (mul_le_mul_of_nonneg_left (ok s k).2.2 (toll_ok _))
      rw [toll,pow_sub₀ 2 (by norm_num : (2:ℝ) ≠ 0) le]
      exact le_of_eq (by field_simp)
    _ ≤ _ := by
      rw [←Finset.sum_div,←Finset.sum_mul,toll]
      change total A * 2 / _ ≤ _
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right L
        (by norm_num : (0:ℝ) ≤ 2)) (by positivity)).trans (le_of_eq (by ring))

variable (U : Bag → Bag)

def Handled (s t : Bag) := Safe s t ∨ Fits (U t) s t

theorem expanded_control : Control (Handled U) := by
  intro t A ht h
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

#print axioms fits_cost
#print axioms expanded_control
end Reverse

end
end FactorPoset.Filter
