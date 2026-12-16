import ExchangeColumn
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


/-- If the three outputs are absent at the start, a proper common
refinement of two destinations has a forced form one step later. -/
theorem meet_three (hw : 1<w) (ha : 1<a) (ab : a<b) (hx : High 1 x)
    (sz : card x = 5) (np : w*a ∉ x) (nq : w*b ∉ x) (ni : i ∉ x)
    (h : up x z) (ne : x ≠ z)
    (u : up z (w*b ::ₘ a ::ₘ i ::ₘ 0)) (v : up z (w*a ::ₘ b ::ₘ i ::ₘ 0)) :
    z = w ::ₘ a ::ₘ b ::ₘ i ::ₘ 0 := by
  have lt := Nat.mul_lt_mul_of_pos_left ab (show 0<w by omega)
  have gb : b < w*b := by rw [mul_comm];exact grow (by omega) hw
  have low : 3 < card z := by
    by_contra! le
    have e := (up_same u (by simp;omega)).symm.trans (up_same v (by simp;omega))
    have f : w*b ::ₘ a ::ₘ (0:Bag) = w*a ::ₘ b ::ₘ (0:Bag) := by
      apply add_right_cancel (b:=i ::ₘ (0:Bag))
      simpa only [cons_add,zero_add] using e
    have m : w*b ∈ w*a ::ₘ b ::ₘ (0:Bag) := by rw [←f];simp
    simp at m;omega
  have high : card z < card x := lt_of_not_ge fun g => ne (up_same h g)
  have m : i ∈ z := by
    by_contra n
    rw [cons_swap a i,cons_swap (w*b) i] at u
    rw [cons_swap b i,cons_swap (w*a) i] at v
    obtain ⟨l,k,e,_⟩ := split_new (up_adj u (by simp;omega)) n
    obtain ⟨_,_,f,_⟩ := split_new (up_adj v (by simp;omega)) n
    exact only_new (up_adj h (by omega)) np nq lt.ne (by rw [f];simp) (by rw [e];simp)
  obtain ⟨s,rfl⟩ := exists_cons_of_mem m
  obtain ⟨j,k,e,_⟩ := split_new (up_adj h (by omega)) ni
  obtain ⟨hi,hs⟩ := high_cons.mp (high_mono hx h)
  rw [cons_swap a i,cons_swap (w*b) i] at u
  rw [cons_swap b i,cons_swap (w*a) i] at v
  have len : card s = 3 := by rw [e] at sz;simp at sz;omega
  have f := forced_shape ha ab
    (up_adj (cancel_common (by omega) hs u) (by simp [len]))
    (up_adj (cancel_common (by omega) hs v) (by simp [len]))
    (fun m => nq (by rw [e];simp [m])) (fun m => np (by rw [e];simp [m]))
  rw [f]
  simp only [cons_swap]

#print axioms meet_three
end Reverse

end
end FactorPoset.Filter
