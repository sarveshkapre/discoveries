import SumRule
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}


def Krow (w : ℕ) (t x : Bag) : ℤ :=
  (if up (w ::ₘ x) t then 1 else 0) -
    ∑ z ∈ ((cone x).erase x).attach, Krow w t z.val
termination_by card x
decreasing_by
  exact lt_of_not_ge fun le => (Finset.mem_erase.mp z.property).1
    (up_same (mem_cone.mp (Finset.mem_erase.mp z.property).2) le).symm

theorem sum_Krow (w : ℕ) (t x : Bag) :
    ∑ y ∈ cone x, Krow w t y = if up (w ::ₘ x) t then 1 else 0 := by
  rw [←Finset.add_sum_erase _ _ (mem_cone.mpr .refl),Krow.eq_1 w t x,
      Finset.sum_attach ((cone x).erase x) (Krow w t),sub_add_cancel]

lemma identify_Krow (w : ℕ) (t x : Bag) (f : Bag → ℤ)
    (h : ∀ z, up x z → (∑ y ∈ cone z, f y) = if up (w ::ₘ z) t then 1 else 0) :
    Krow w t x = f x := by
  apply sub_eq_zero.mp
  apply zeta_zero (x:=x) (fun y => Krow w t y - f y)
  intro z hz
  rw [Finset.sum_sub_distrib,sum_Krow,h z hz,sub_self]

theorem Krow_keep (hw : 1<w) (hx : High 1 x) (s : Bag) :
    Krow w (w ::ₘ s) x = point s x := by
  apply identify_Krow
  intro z hz
  rw [point_sum]
  exact if_congr ⟨fun h => stay h w,cancel_common (by omega) (high_mono hx hz)⟩ rfl rfl

lemma Krow_reach (h : Krow w t x ≠ 0) : up (w ::ₘ x) t := by
  by_contra n
  apply h
  apply identify_Krow w t x (fun _ => 0)
  intro z hz
  rw [Finset.sum_const_zero,if_neg (fun e => n ((stay hz w).trans e))]

theorem Krow_sum (w : ℕ) (hn : 0 < card x) :
    (∑ t ∈ cone (w ::ₘ x), Krow w t x * value t) = 0 := by
  apply zeta_zero (x:=x) (fun z => ∑ t ∈ cone (w ::ₘ x), Krow w t z * value t)
  intro z hz
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl ?_).trans (marked_sum w hn hz)
  intro t _
  rw [← Finset.sum_mul,sum_Krow]

theorem Krow_rec (hw : 1<w) (hx : High 1 x) (hn : 0 < card x) :
    value (w ::ₘ x) = -∑ t ∈ (cone (w ::ₘ x)).erase (w ::ₘ x), Krow w t x * value t := by
  have g := Krow_sum w hn
  rw [←Finset.add_sum_erase _ _ (mem_cone.mpr .refl),Krow_keep hw hx,
      point,if_pos rfl,one_mul] at g
  exact eq_neg_of_add_eq_zero_left g
#print axioms Krow_rec

end
end FactorPoset.Filter
