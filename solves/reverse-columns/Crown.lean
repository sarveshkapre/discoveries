import Retained
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


def Matches (s t : Bag) := High 1 s ∧ up s t ∧ s ≠ t ∧ Retains s t

theorem crown (t : Bag) (ht : High 1 t) :
    ∃ A : Finset Bag, (∀ s, Matches s t → s ∈ A) ∧ total A ≤ load t / 2 := by
  induction t using (measure Multiset.card).wf.induction with
  | h t ih =>
    by_cases nz : t = 0
    · subst t
      refine ⟨∅,?_,?_⟩
      · rintro s ⟨_,e,n,_⟩
        have p := nonzero_up (card_pos.mpr n) e
        simp at p
      simpa [total] using half_pos (lpos ht) |>.le
    obtain ⟨r,eq⟩ := exists_cons_of_mem (top_mem nz)
    let w := peak t
    have tr : t = w ::ₘ r := eq
    have hh : High 1 (w ::ₘ r) := by rwa [←tr]
    obtain ⟨A,cover,hA⟩ := one_root w
    have lt : card r < card t := by rw [tr,card_cons];omega
    obtain ⟨B,prev,hB⟩ := ih r lt (high_cons.mp hh).2
    refine ⟨attach A (insert r B),?_,?_⟩
    · rintro s ⟨hs,e,n,k⟩
      have p : peak s < w := strict_peak hs e n k
      rw [tr] at e k
      obtain ⟨u,v,uv,hu,m,d,hv,g,h⟩ := extract hs e p k
      have q : v ∈ insert r B := by
        by_cases f : v=r
        · simp [f]
        exact Finset.mem_insert_of_mem (prev v ⟨hv,g,f,h⟩)
      exact Finset.mem_image.mpr ⟨(u,v),Finset.mem_product.mpr ⟨cover u hu m d,q⟩,uv.symm⟩
    apply le_trans (combine _ _)
    rw [tr,lcons]
    have e : total (insert r B) ≤ load r + load r/2 :=
      (plus_one _ _).trans (add_le_add le_rfl hB)
    exact (mul_le_mul hA e (total_nonneg _) (div_nonneg (Tree.nonneg _) (by norm_num))).trans
      (by apply le_of_eq;ring)

theorem retained_sum (ht : High 1 t) (h : ∀ s ∈ A, Matches s t) :
    ∑ s ∈ A, load s ≤ load t / 2 := by
  obtain ⟨B,cv,g⟩ := crown t ht
  exact le_trans (mono (show A ⊆ B from fun _ m => cv _ (h _ m))) g

#print axioms retained_sum
end Reverse

end
end FactorPoset.Filter
