import Placements
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}

namespace Tree

lemma forced_shape (hc : 1<c) (cb : c < b) (hu : step z (w*b ::ₘ c ::ₘ r)) (hv : step z (w*c ::ₘ b ::ₘ r))
    (na : w*b ∉ z) (nb : w*c ∉ z) : z = w ::ₘ c ::ₘ b ::ₘ r := by
  obtain ⟨i,j,e,ij⟩ := split_new hu na
  obtain ⟨k,l,f,_⟩ := split_new hv nb
  have eq : i ::ₘ j ::ₘ c ::ₘ (0:Bag) = k ::ₘ l ::ₘ b ::ₘ (0:Bag) := by
    apply add_right_cancel (b:=r)
    simpa only [cons_add,zero_add] using e.symm.trans f
  have v : b ∈ i ::ₘ j ::ₘ c ::ₘ (0:Bag) := by rw [eq];simp
  simp only [mem_cons,notMem_zero,or_false] at v
  rw [e]
  rcases v with h|h|h
  · subst i; rw [mul_comm] at ij;rw [Nat.eq_of_mul_eq_mul_right (show 0 < b by omega) ij];simp only [cons_swap]
  · subst j; rw [Nat.eq_of_mul_eq_mul_right (show 0 < b by omega) ij];simp only [cons_swap]
  · omega


lemma two_shape (hw : 1<w) (hx : High 1 x) (hm : ∀ a ∈ x, a ≤ w)
    (sz : card t + 1 = card x) (nz : Krow w t x ≠ 0) :
    ∃ (a b : ℕ) (r : Bag), 1 < a ∧ a < b ∧ b ≤ w ∧
      x = w ::ₘ a ::ₘ b ::ₘ r ∧ t = w*a ::ₘ w*b ::ₘ r ∧ Krow w t x = -1 := by
  have nt := miss_mark hw hx (show t ≠ w ::ₘ x by intro g;rw [g] at sz;simp at sz;omega) nz
  obtain ⟨a,b,r,ha,ab,rfl,u,v⟩ := competing hw hx nz (by omega)
  have hb := ha.trans ab
  have p := up_adj u (by simp at sz ⊢;omega)
  have q := up_adj v (by simp at sz ⊢;omega)
  have eq := forced_shape ha ab p q (fun h => (grow hw hb).not_ge (hm _ h))
    (fun h => (grow hw ha).not_ge (hm _ h))
  have bw := hm b (by simp [eq])
  refine ⟨a,b,r,ha,ab,bw,eq,rfl,?_⟩
  have lt : Below w r := by
    intro i hi
    have l := hm i (by simp [eq,hi])
    exact lt_of_le_of_ne l (by rintro rfl;exact nt (by simp [hi]))
  have hf := below_free lt (show High 1 r from fun i m => hx _ (by simp [eq,m]))
  let A := w*b ::ₘ a ::ₘ r
  let B := w*a ::ₘ b ::ₘ r
  have diff : A ≠ B := by
    intro g
    have m : w*b ∈ B := by rw [←g];simp [A]
    have mx := Nat.mul_lt_mul_of_pos_left ab (show 0<w by omega)
    have gb := grow hw hb
    simp only [B,mem_cons] at m
    rcases m with h|h|h
    · omega
    · omega
    · exact gb.not_ge (lt _ h).le
  have g : Krow w (w*a ::ₘ w*b ::ₘ r) x = point A x + point B x - point x x := by
    apply identify_Krow w _ x (fun y => point A y + point B y - point x y)
    intro z hz
    have path : up (w ::ₘ z) (w*a ::ₘ w*b ::ₘ r) ↔ up z A ∨ up z B := by
      simpa only [A,B,cons_swap a (w*b),cons_swap b (w*a)] using
        (double_path (z:=z) hw nt hf)
    have meet : up z x ↔ up z A ∧ up z B := by
      constructor
      · exact fun y => ⟨y.trans u,y.trans v⟩
      · rintro ⟨s,t⟩
        by_cases e : x=z
        · rw [e]
        have l : card z < card x := lt_of_not_ge (fun g => e (up_same hz g))
        exact (diff ((up_same s (by simp only [A,card_cons] at sz ⊢;omega)).symm.trans
          (up_same t (by simp only [B,card_cons] at sz ⊢;omega)))).elim
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,point_sum,point_sum,point_sum,
      if_congr path rfl rfl,if_congr meet rfl rfl]
    split_ifs <;> first | decide | tauto
  have na : x ≠ A := by intro e;rw [e] at sz;simp [A] at sz
  have nb : x ≠ B := by intro e;rw [e] at sz;simp [B] at sz
  simp [g,point,na,nb]

#print axioms two_shape
end Tree

end
end FactorPoset.Filter
