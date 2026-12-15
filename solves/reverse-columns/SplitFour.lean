import Residual
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


lemma make_four (hx : High 1 x) (m : 4 ∉ x) (e : x.prod = 4) :
    x = 2 ::ₘ 2 ::ₘ 0 := by
  have h : x ≠ 0 := by intro g;rw [g] at e;simp at e
  obtain ⟨a,k⟩ := card_pos_iff_exists_mem.mp (card_pos.mpr h)
  obtain ⟨u,rfl⟩ := exists_cons_of_mem k
  obtain ⟨ha,hu⟩ := high_cons.mp hx
  rw [prod_cons] at e
  have n : u ≠ 0 := by
    intro g
    rw [g,prod_zero,mul_one] at e
    exact m (by simp [e])
  have l := greater hu n
  have pa : a = 2 := by nlinarith
  subst a
  have g : u.prod = 2 := by omega
  obtain ⟨b,k⟩ := card_pos_iff_exists_mem.mp (card_pos.mpr n)
  obtain ⟨v,rfl⟩ := exists_cons_of_mem k
  obtain ⟨hb,hv⟩ := high_cons.mp hu
  rw [prod_cons] at g
  by_cases z : v = 0
  · rw [z,prod_zero,mul_one] at g
    rw [g,z]
  have y := greater hv z
  nlinarith

lemma split_four (hx : High 1 x) (m : 4 ∉ x) (h : up x (4 ::ₘ r)) :
    up x (2 ::ₘ 2 ::ₘ r) := by
  obtain ⟨u,v,rfl,k,q⟩ := isolate h
  have e := make_four (high_add.mp hx).1 (fun h => m (by simp [h]))
    (by simpa using up_prod k)
  rw [e,cons_add,cons_add,zero_add]
  exact stay (stay q _) _

lemma produced (hr : High 1 r) (na : 4 ∉ r) (h : up (2 ::ₘ 2 ::ₘ r) z) (m : 4 ∈ z) :
    up (4 ::ₘ r) z := by
  obtain ⟨s,rfl⟩ := exists_cons_of_mem m
  have e := split_four (by simp [hr]) (by simp [na]) h
  exact stay (cancel_common (by decide) hr (cancel_common (by decide)
    (high_cons.mpr ⟨by decide,hr⟩) e)) _

/-- Inclusion-exclusion when the common part of the two destinations
has two maximal elements whose only common refinement here is x. -/
theorem binary_fork {A B C D : Bag}
    (path : ∀ z : Bag, up x z → (up (w ::ₘ z) t ↔ up z A ∨ up z B))
    (meet : ∀ z : Bag, up x z → (up z A ∧ up z B ↔ up z C ∨ up z D))
    (both_ways : ∀ z : Bag, up x z → (up z C ∧ up z D ↔ up z x))
    (n1 : x ≠ A) (n2 : x ≠ B) (n3 : x ≠ C) (n4 : x ≠ D) :
    Krow w t x = 1 := by
  have e : Krow w t x = point A x + point B x - point C x - point D x + point x x := by
    apply identify_Krow w t x (fun y => point A y + point B y - point C y - point D y + point x y)
    intro z h
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
      Finset.sum_add_distrib,point_sum,point_sum,point_sum,point_sum,point_sum,
      if_congr (path z h) rfl rfl,←if_congr (both_ways z h) rfl rfl]
    have g := meet z h
    split_ifs <;> first | decide | tauto
  simp [e,point,n1,n2,n3,n4]

#print axioms binary_fork
end Reverse

end
end FactorPoset.Filter
