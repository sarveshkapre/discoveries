import Stitch
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


def layer (w : ℕ) (x t : Bag) (k : ℕ) :=
  ((cone x).erase x).filter fun z => card z = card t + k ∧ Krow w t z ≠ 0

lemma proper (m : z ∈ layer w x t n) :
    up x z ∧ x ≠ z ∧ card z = card t + n ∧ Krow w t z ≠ 0 := by
  obtain ⟨g,h⟩ := Finset.mem_filter.mp m
  obtain ⟨ne,hz⟩ := Finset.mem_erase.mp g
  exact ⟨mem_cone.mp hz,ne.symm,h⟩

lemma layer_sum (nt : w ∉ t) (hs : card x ≤ card t+2) (nz : Krow w t x ≠ 0) :
    Krow w t x = 1 - (∑ z ∈ layer w x t 0, Krow w t z) -
      ∑ z ∈ layer w x t 1, Krow w t z := by
  have h : ∑ z ∈ (cone x).erase x, Krow w t z =
      (∑ z ∈ layer w x t 0, Krow w t z) + ∑ z ∈ layer w x t 1, Krow w t z := by
    unfold layer
    rw [Finset.sum_filter,Finset.sum_filter,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro z m
    by_cases k : Krow w t z = 0
    · simp [k]
    obtain ⟨ne,u⟩ := Finset.mem_erase.mp m
    have lo : card t ≤ card z := by
      by_contra! l
      have q := up_same (Krow_reach k) (by rw [card_cons];omega)
      exact nt (by rw [←q];simp)
    have hi : card z < card x := lt_of_not_ge (fun g => ne (up_same (mem_cone.mp u) g).symm)
    split_ifs <;> omega
  conv_lhs => rw [Krow.eq_1,if_pos (Krow_reach nz),Finset.sum_attach _ (Krow w t),h]
  ring

lemma layer_zero (hw : 1 < w) (hx : High 1 x) (t : Bag) :
    (∑ z ∈ layer w x t 0, Krow w t z) = ((layer w x t 0).card:ℤ) ∧
    (layer w x t 0).card ≤ card t := by
  have h : ∀ z ∈ layer w x t 0, Krow w t z = 1 ∧ ∃ a ∈ z, t = plug w z a := by
    intro z m
    obtain ⟨u,_,e,k⟩ := proper m
    exact immediate hw (high_mono hx u) (by omega) k
  constructor
  · rw [Finset.sum_congr rfl (fun z m => (h z m).1)]
    simp
  let f (p : ℕ) := p/w ::ₘ (t.erase p)
  have sub : layer w x t 0 ⊆ t.toFinset.image f := by
    intro z m
    obtain ⟨_,a,ma,e⟩ := h z m
    apply Finset.mem_image.mpr
    refine ⟨w*a,by simp [e,plug],?_⟩
    simp only [f,e,plug,erase_cons_head,Nat.mul_div_cancel_left a (show 0<w by omega),
      cons_erase ma]
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (toFinset_card_le t))

lemma second_range (hw : 1 < w) (hx : High 1 x) (ht : w ∉ t)
    (sz : card x = card t+1) (nz : Krow w t x ≠ 0) :
    1 - (card t:ℤ) ≤ Krow w t x ∧ Krow w t x ≤ 1 := by
  have z : layer w x t 1 = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro y m
    obtain ⟨u,ne,e,_⟩ := proper m
    exact ne (up_same u (by omega))
  obtain ⟨sum,b⟩ := layer_zero hw hx t
  have e := layer_sum ht (by omega) nz
  rw [z,sum,Finset.sum_empty] at e
  omega

#print axioms second_range
end Reverse

end
end FactorPoset.Filter
