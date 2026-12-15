import Crown
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


def coeff (s t : Bag) := if s=t then (0:ℤ) else Krow (peak s) t (s.erase (peak s))

def toll (s : Bag) := load s / 2^card s

def flow (s t : Bag) := toll s * |(coeff s t : ℝ)|

def Ordinary (s t : Bag) :=
  Retains s t ∧ |(coeff s t:ℝ)| ≤ 2^(card s - card t)

lemma coeff_eq (hm : ∀ a ∈ x, a ≤ w) (ne : w ::ₘ x ≠ t) :
    coeff (w ::ₘ x) t = Krow w t x := by
  rw [coeff,if_neg ne,top_peak hm,erase_cons_head]

lemma toll_ok (s : Bag) : 0 ≤ toll s :=
  div_nonneg (lnonneg _) (by positivity)

lemma flow_ok (s t : Bag) : 0 ≤ flow s t := mul_nonneg (toll_ok _) (abs_nonneg _)

lemma reaches (ne : s ≠ 0) (nz : coeff s t ≠ 0) : up s t ∧ s ≠ t := by
  have k : s ≠ t := by intro h;apply nz;rw [coeff,if_pos h]
  rw [coeff,if_neg k] at nz
  have e := Krow_reach nz
  rw [cons_erase (top_mem ne)] at e
  exact ⟨e,k⟩

theorem ordinary_bound (ht : High 1 t) (h : ∀ s ∈ A, High 1 s ∧ s ≠ 0 ∧ Ordinary s t) :
    ∑ s ∈ A, flow s t ≤ toll t / 2 := by
  let B := A.filter fun s => coeff s t ≠ 0
  have sub : B ⊆ A := Finset.filter_subset _ _
  have e : ∑ s ∈ B, flow s t = ∑ s ∈ A, flow s t := by
    apply Finset.sum_subset sub
    intro s m n
    have z : coeff s t = 0 := by_contra fun u => n (Finset.mem_filter.mpr ⟨m,u⟩)
    simp [flow,z]
  have g : ∀ s ∈ B, Matches s t := by
    intro s m
    obtain ⟨hs,ne,k⟩ := h s (sub m)
    obtain ⟨p,q⟩ := reaches ne (Finset.mem_filter.mp m).2
    exact ⟨hs,p,q,k.1⟩
  rw [←e]
  calc
    _ ≤ ∑ s ∈ B, load s / 2^card t := by
      apply Finset.sum_le_sum
      intro s m
      apply le_trans (mul_le_mul_of_nonneg_left (h s (sub m)).2.2.2 (toll_ok s))
      rw [toll,pow_sub₀ 2 (by norm_num : (2:ℝ) ≠ 0) (up_card (g s m).2.1)]
      exact le_of_eq (by field_simp)
    _ ≤ _ := by
      rw [←Finset.sum_div,toll,div_right_comm]
      exact div_le_div_of_nonneg_right (retained_sum ht g) (by positivity)

#print axioms ordinary_bound
end Reverse

end
end FactorPoset.Filter
