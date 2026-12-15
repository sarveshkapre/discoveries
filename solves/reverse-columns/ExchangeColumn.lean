import Undo
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


theorem exchange_bulk (ht : High 1 t) (h : ∀ s ∈ A, High 1 s ∧ Exchange s t) :
    ∑ s ∈ A, bulk s ≤ bulk t := by
  have hx : ∀ s ∈ A, Exchange s t := fun s m => (h s m).2
  rcases A.eq_empty_or_nonempty with rfl | ⟨s,m⟩
  · rw [Finset.sum_empty];exact (bulk_pos ht).le
  have len : 2 ≤ card t := by
    obtain ⟨w,a,b,c,d,i,j,r,_,e,_⟩ := hx s m
    simp [e,output]
  unfold Exchange at hx
  choose! W U V C D I J R H using hx
  let f := fun s => ((W s,V s),(C s,J s))
  let T := splits (peak t) ×ˢ splits (second t)
  have maps : A.image f ⊆ T := by
    intro p mp
    obtain ⟨s,m,rfl⟩ := Finset.mem_image.mp mp
    obtain ⟨e,_,u,v,_,_,l,_⟩ := H s m
    have hs := (h s m).1
    rw [e] at hs
    simp only [supply,high_cons] at hs
    exact Finset.mem_product.mpr ⟨criteria.mpr ⟨hs.1,hs.2.2.1,u⟩,
      criteria.mpr ⟨hs.2.2.2.1,hs.2.2.2.2.2.1,l.trans v⟩⟩
  have inj : Set.InjOn f (↑A) := by
    intro x mx y my g
    obtain ⟨sx,tx,px,qx,bx,_,_,dx,_⟩ := H x mx
    obtain ⟨sy,ty,py,qy,by',_,_,dy,_⟩ := H y my
    obtain ⟨f1,f2⟩ := Prod.mk.inj g
    obtain ⟨w,b⟩ := Prod.mk.inj f1
    obtain ⟨c,j⟩ := Prod.mk.inj f2
    have hy := (h y my).1
    rw [sy] at hy
    simp only [supply,high_cons] at hy
    have pw := hy.1
    have pj := hy.2.2.2.2.2.1
    rw [w] at qx
    have a := Nat.eq_of_mul_eq_mul_left (show 0 < W y by omega) (qx.trans qy.symm)
    rw [w,b,j] at dx
    have d := Nat.eq_of_mul_eq_mul_right (show 0 < J y by omega) (dx.trans dy.symm)
    rw [b,c] at bx
    have i := bx.symm.trans by'
    rw [w,a,b,i] at tx
    have r := tx.symm.trans ty
    simp only [output,cons_inj_right] at r
    rw [w,a,b,c,d,j,r] at sx
    exact sx.trans sy.symm
  let g := fun p : (ℕ × ℕ) × ℕ × ℕ => pairCost p.1 * pairCost p.2 * scale t
  calc
    _ ≤ ∑ s ∈ A, g (f s) := by
      refine Finset.sum_le_sum fun s m => ?_
      obtain ⟨e,k,p,q,_,a,_⟩ := H s m
      exact undo (h s m).1 e k p q a
    _ = ∑ p ∈ A.image f, g p := (Finset.sum_image inj).symm
    _ ≤ ∑ p ∈ T, g p := Finset.sum_le_sum_of_subset_of_nonneg maps
      (fun _ _ _ => mul_nonneg (mul_nonneg (pair_ok _) (pair_ok _)) (scale_ok ht))
    _ ≤ _ := two_splits ht len

theorem exchange_bound (ht : High 1 t) (h : ∀ s ∈ A, High 1 s ∧ Exchange s t) :
    ∑ s ∈ A, flow s t ≤ toll t / 512 := by
  calc
    _ ≤ ∑ s ∈ A, bulk s / 8^(card t+3) := by
      apply Finset.sum_le_sum
      intro s m
      obtain ⟨w,a,b,c,d,i,j,r,e,k,_,_,_,_,_,_,l⟩ := (h s m).2
      have len : card s = card t + 3 := by simp [e,k,supply,output]
      exact (mul_le_of_le_one_right (toll_ok _) l).trans (by rw [toll_eq,len])
    _ ≤ _ := by
      rw [←Finset.sum_div,toll_eq,div_div, pow_add]
      norm_num
      exact div_le_div_of_nonneg_right (exchange_bulk ht h) (by positivity)

#print axioms exchange_bound
end Reverse

end
end FactorPoset.Filter
