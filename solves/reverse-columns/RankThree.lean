import LocalSum
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


lemma four_middle (lx : card x = 4) (lt : card t = 2) :
    (layer w x t 1).card ≤ 6 := by
  let D := (Finset.range 4 ×ˢ Finset.range 4).filter fun p => p.1 < p.2
  let f := fun p : ℕ × ℕ => (↑(mergeAt (line x) p.1 p.2) : Bag)
  have sub : layer w x t 1 ⊆ D.image f := by
    intro z m
    obtain ⟨h,_,l,_⟩ := proper m
    have u : step (line x : Bag) z := by rw [lined];exact up_adj h (by omega)
    obtain ⟨i,j,hi,hj,e⟩ := oneMerge_iff.mp (to_merge u)
    rw [len_line,lx] at hj
    exact Finset.mem_image.mpr ⟨(i,j),by simp [D,hi,hj,hi.trans hj],by simp [f,e]⟩
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (by decide : D.card ≤ 6))

lemma five_middle (hw : 1 < w) (hx : High 1 x) (lx : card x = 5)
    (lt : card t = 3) (ap : Apart x t) :
    (layer w x t 1).card ≤ 3 := by
  let f (i : ℕ) := w ::ₘ i ::ₘ (t.erase i).map (· / w)
  have sub : layer w x t 1 ⊆ t.toFinset.image f := by
    intro z m
    obtain ⟨h,ne,l,k⟩ := proper m
    obtain ⟨a,b,r,ha,ab,e,u,v⟩ := competing hw (high_mono hx h) k (by omega)
    rw [e,card_cons,card_cons] at lt
    obtain ⟨i,m⟩ := card_pos_iff_exists_mem.mp (show 0<card r by omega)
    obtain ⟨r',rfl⟩ := exists_cons_of_mem m
    have z0 : r' = 0 := card_eq_zero.mp (by rw [card_cons] at lt;omega)
    subst r'
    have r := meet_three hw ha ab hx lx (fun m => ap _ m (by simp [e]))
      (fun m => ap _ m (by simp [e])) (i:=i) (fun m => ap _ m (by simp [e])) h ne u v
    refine Finset.mem_image.mpr ⟨i,by simp [e],?_⟩
    dsimp only [f]
    rw [e,cons_swap (w*b) i,cons_swap (w*a) i,erase_cons_head,r]
    simp only [map_cons,map_zero,Nat.mul_div_cancel_left _ (show 0<w by omega),cons_swap]
  exact (Finset.card_le_card sub).trans
    (Finset.card_image_le.trans ((toFinset_card_le t).trans lt.le))

theorem rank_bound (hw : 1 < w) (hx : High 1 x) (ap : Apart (w ::ₘ x) t)
    (sz : (card x = 4 ∧ card t = 2) ∨ (card x = 5 ∧ card t = 3))
    (nz : Krow w t x ≠ 0) : |(Krow w t x : ℝ)| ≤ 8 := by
  have nt := ap w (by simp)
  have co : (layer w x t 1).card * (card t - 1) ≤ 6 ∧ (layer w x t 1).card ≤ 6 := by
    rcases sz with ⟨a,b⟩|⟨a,b⟩
    · have m := four_middle (w:=w) a b
      simp [b,m]
    have m := five_middle hw hx a b (fun i hi => ap i (by simp [hi]))
    rw [b];omega
  let S := layer w x t 1
  have h : ∀ z ∈ S, 1 - (card t:ℤ) ≤ Krow w t z ∧ Krow w t z ≤ 1 := by
    intro z m
    obtain ⟨u,_,e,k⟩ := proper m
    exact second_range hw (high_mono hx u) nt e k
  have lo := Finset.sum_le_sum (s:=S) fun z m => (h z m).1
  have hi := Finset.sum_le_sum (s:=S) fun z m => (h z m).2
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,S] at lo hi
  have le : -6 ≤ ((layer w x t 1).card:ℤ) * (1 - (card t:ℤ)) := by
    have e : ((layer w x t 1).card:ℤ) * ((card t:ℤ)-1) ≤ 6 := by
      have v := co.1
      have y : ((layer w x t 1).card:ℤ) * ((card t - 1:ℕ):ℤ) ≤ 6 := by exact_mod_cast v
      rw [Nat.cast_sub (by omega),Nat.cast_one] at y
      exact y
    linarith
  obtain ⟨sum,b⟩ := layer_zero hw hx t
  have k := layer_sum nt (by omega) nz
  have f : |Krow w t x| ≤ 8 := abs_le.mpr ⟨by omega,by omega⟩
  exact_mod_cast f

#print axioms rank_bound
end Reverse

end
end FactorPoset.Filter
