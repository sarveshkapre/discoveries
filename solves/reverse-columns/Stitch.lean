import Fork
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


lemma join_pairs {e f g l : ℕ}
    (hx : High 1 x) (ab : a < b) (bc : b*c = i) (ad : a*d = i)
    (ef : e*f = w*b) (gl : g*l = w*a)
    (s : x = a ::ₘ b ::ₘ c ::ₘ e ::ₘ f ::ₘ 0)
    (t : x = b ::ₘ a ::ₘ d ::ₘ g ::ₘ l ::ₘ 0) :
    ∃ j, c*j = w*a ∧ d*j = w*b ∧ x = supply a b c d j 0 := by
  have cpos := hx c (by simp [s])
  rw [cons_swap b a] at t
  have q := s.symm.trans t
  simp only [cons_inj_right] at q
  rcases cons_eq_cons.mp q with ⟨cd,_⟩ | ⟨_,r,p,k⟩
  · rw [←cd] at ad
    exact (ab.ne (Nat.eq_of_mul_eq_mul_right (show 0<c by omega) (ad.trans bc.symm))).elim
  have one : card r = 1 := by
    have h := congrArg Multiset.card p
    simp at h
    omega
  obtain ⟨j,hj⟩ := card_pos_iff_exists_mem.mp (show 0<card r by omega)
  obtain ⟨y,rfl⟩ := exists_cons_of_mem hj
  have z : y = 0 := by simpa using one
  subst y
  have P := congrArg Multiset.prod p
  have Q := congrArg Multiset.prod k
  simp at P Q
  refine ⟨j,?_,?_,?_⟩
  · rw [←gl];exact Q.symm
  · rw [←ef];exact P.symm
  rw [s,p];rfl

theorem cross_core (hw : 1 < w) (ha : 1 < a) (ab : a < b) (hx : High 1 x)
    (sz : card x = 5) (np : w*a ∉ x) (nq : w*b ∉ x) (ni : i ∉ x)
    (hi : 1 < i) (sm : i < w)
    (u : up x (w*b ::ₘ a ::ₘ i ::ₘ 0)) (v : up x (w*a ::ₘ b ::ₘ i ::ₘ 0))
    (nz : Krow w (output w a b i 0) x ≠ 0) :
    Krow w (output w a b i 0) x = -1 ∧
      ∃ c d j, b*c = i ∧ a*d = i ∧ c*j = w*a ∧ d*j = w*b ∧ x = supply a b c d j 0 := by
  obtain ⟨k,no⟩ := fork hw ha ab hx sz np nq ni hi sm u v nz
  have U := pairing sz nq ni u
  have V := pairing sz np ni v
  obtain ⟨c,e,f,s,bc,ef⟩ := relocate ab.ne (ha.trans ab) (pair_member V) U no
  rw [cons_swap a b] at no
  obtain ⟨d,g,l,t,ad,gl⟩ := relocate ab.ne.symm ha (pair_member U) V no
  obtain ⟨j,cj,dj,h⟩ := join_pairs hx ab bc ad ef gl s t
  exact ⟨k,c,d,j,bc,ad,cj,dj,h⟩

#print axioms cross_core
end Reverse

end
end FactorPoset.Filter
