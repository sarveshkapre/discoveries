import AllRoots
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


lemma high_split (hx : High 1 x) (h : up x (a ::ₘ r)) (p : peak x < a) :
    ∃ u v, x = u+v ∧ High 1 u ∧ u.prod = a ∧ 2 ≤ card u ∧ High 1 v ∧ up v r := by
  apply forced_split hx h
  rw [count_eq_zero.mpr (fun m => p.not_ge (le_peak m))]
  exact Nat.zero_le _

theorem two_large (ht : High 1 t) (e : t = a ::ₘ b ::ₘ r)
    (h : ∀ s ∈ A, High 1 s ∧ up s t ∧ peak s < a ∧ peak s < b) :
    total A ≤ spread t * load t / 9 := by
  have hr : High 1 r := fun i m => ht i (by simp [e,m])
  obtain ⟨B,cv,cost⟩ := all_roots r hr
  obtain ⟨D,cd,bd⟩ := one_root a
  obtain ⟨E,ce,be⟩ := one_root b
  have sub : A ⊆ attach D (attach E B) := by
    intro s m
    obtain ⟨hs,u,p,q⟩ := h s m
    rw [e] at u
    obtain ⟨x,y,f,k,l,n,h1,h2⟩ := high_split hs u p
    have sm : y ≤ s := by rw [f];exact le_add_left _ _
    obtain ⟨v,z,g,hv,hp,hl,hz,hq⟩ := high_split h1 h2 ((peak_le sm).trans_lt q)
    have k1 : y ∈ attach E B := Finset.mem_image.mpr
      ⟨(v,z),Finset.mem_product.mpr ⟨ce v hv hp hl,cv z hz hq⟩,g.symm⟩
    exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_product.mpr ⟨cd x k l n,k1⟩,f.symm⟩
  have y : r ≤ t := by rw [e];exact (le_cons_self _ _).trans (le_cons_self _ _)
  have z := cost.trans (mul_le_mul_of_nonneg_right (spread_mono y) (lnonneg _))
  have h1 := (combine E B).trans (mul_le_mul be z (total_nonneg _)
    (div_nonneg (Tree.nonneg _) (by norm_num)))
  refine (mono sub).trans ((combine _ _).trans
    ((mul_le_mul bd h1 (total_nonneg _) (div_nonneg (Tree.nonneg _) (by norm_num))).trans ?_))
  rw [e,lcons,lcons]
  exact le_of_eq (by ring)

def subclass (t : Bag) (A : Finset Bag) :=
  ∀ s ∈ A, High 1 s ∧ s ≠ 0 ∧ t ∈ pending s

theorem joint (ht : High 1 t) (h : subclass t A) :
    total A ≤ spread t * load t / 9 := by
  rcases A.eq_empty_or_nonempty with rfl|non
  · rw [total,Finset.sum_empty]
    exact div_nonneg (mul_nonneg (by unfold spread;positivity) (lnonneg _)) (by norm_num)
  obtain ⟨x,m,maximal⟩ := Finset.exists_max_image A peak non
  obtain ⟨hx,nx,k⟩ := h x m
  obtain ⟨_,_,_,a,b,r,ha,ab,e,_⟩ := pending_structure hx nx k
  have hw := hx _ (top_mem nx)
  apply two_large ht e
  intro s l
  obtain ⟨hs,_,v⟩ := h s l
  exact ⟨hs,mem_cone.mp (Finset.mem_filter.mp v).1,
    (maximal s l).trans_lt (grow hw ha),(maximal s l).trans_lt (grow hw (ha.trans ab))⟩

#print axioms joint
end Reverse

end
end FactorPoset.Filter
