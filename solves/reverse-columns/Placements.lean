import Criterion
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}

namespace Tree

lemma competing (hw : 1 < w) (hx : High 1 x) (nz : Krow w t x ≠ 0)
    (sz : card t < card x) :
    ∃ (a b : ℕ) (r : Bag), 1 < a ∧ a < b ∧ t = w*a ::ₘ w*b ::ₘ r ∧
      up x (w*b ::ₘ a ::ₘ r) ∧ up x (w*a ::ₘ b ::ₘ r) := by
  have nt := miss_mark hw hx (show t ≠ w ::ₘ x by intro e;rw [e] at sz;simp at sz) nz
  have h := Krow_reach nz
  rcases peel h with ⟨_,_,rfl⟩|⟨a,r,u,rfl⟩
  · exact (nt (by simp)).elim
  have ha := (high_cons.mp (high_mono hx u)).1
  have other : ∃ (b : ℕ) (s : Bag), up x (b ::ₘ s) ∧ w*a ::ₘ r = w*b ::ₘ s ∧ a ≠ b := by
    by_contra! bad
    apply nz
    have f : Krow w (w*a ::ₘ r) x = point (a ::ₘ r) x := by
      apply identify_Krow
      intro z hz
      rw [point_sum]
      apply if_congr _ rfl rfl
      constructor
      · exact fun e => (stay e w).tail (join w a r)
      intro h'
      rcases peel h' with ⟨_,_,e⟩|⟨b,s,v,e⟩
      · exact (nt (by rw [e];simp)).elim
      have eq := bad b s (hz.trans v) e
      subst b
      rw [cons_inj_right] at e
      rwa [e]
    have diff : x ≠ a ::ₘ r := by intro e;rw [e] at sz;simp at sz
    rw [f,point,if_neg diff]
  obtain ⟨b,s,v,e,ne⟩ := other
  have hb := (high_cons.mp (high_mono hx v)).1
  rcases cons_eq_cons.mp e with ⟨g,_⟩|⟨_,y,rfl,rfl⟩
  · exact (ne (Nat.eq_of_mul_eq_mul_left (by omega) g)).elim
  rw [cons_swap a (w*b)] at u
  rw [cons_swap b (w*a)] at v
  rcases ne.lt_or_gt with ab|ba
  · exact ⟨a,b,y,ha,ab,rfl,u,v⟩
  · exact ⟨b,a,y,hb,ba,cons_swap _ _ _,v,u⟩

theorem no_two (hw : 1 < w) (hx : High 1 x) (hm : ∀ a ∈ x, a ≤ w)
    (sz : card t + 1 = card x) (nz : Krow w t x ≠ 0) : w ∈ x := by
  obtain ⟨a,b,r,ha,ab,rfl,u,v⟩ := competing hw hx nz (by omega)
  have hb := ha.trans ab
  have p := up_adj u (by simp at sz ⊢;omega)
  have q := up_adj v (by simp at sz ⊢;omega)
  exact forced_mark ha ab p q (fun h => (grow hw hb).not_ge (hm _ h))
    (fun h => (grow hw ha).not_ge (hm _ h))

#print axioms competing
#print axioms no_two
end Tree

end
end FactorPoset.Filter
