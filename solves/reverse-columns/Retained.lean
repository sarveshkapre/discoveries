import OneRoot
import Unfold
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


open Bundles

def Retains (s t : Bag) := small (peak s) t ≤ s

lemma lower_threshold (h : a ≤ b) (t : Bag) : small a t ≤ small b t := by
  apply le_iff_count.mpr
  intro c
  simp only [small,count_filter]
  split_ifs <;> omega

lemma peak_le (h : u ≤ s) : peak u ≤ peak s := by
  apply Finset.sup_le
  exact fun i m => le_peak (mem_of_le h (mem_toFinset.mp m))

lemma top_mem (ne : t ≠ 0) : peak t ∈ t := by
  have q : t.toFinset.Nonempty := by
    obtain ⟨a,m⟩ := card_pos_iff_exists_mem.mp (card_pos.mpr ne)
    exact ⟨a,mem_toFinset.mpr m⟩
  obtain ⟨a,m,h⟩ := Finset.exists_max_image t.toFinset id q
  have e : peak t = a := le_antisymm (Finset.sup_le h) (le_peak (mem_toFinset.mp m))
  rw [e]
  exact mem_toFinset.mp m

lemma strict_peak (hs : High 1 s) (e : up s t) (ne : s ≠ t) (k : Retains s t) :
    peak s < peak t := by
  by_contra! g
  have l : small (peak s) t = t := filter_eq_self.mpr (fun _ m => (le_peak m).trans g)
  unfold Retains at k
  rw [l] at k
  obtain ⟨v,rfl⟩ := Multiset.le_iff_exists_add.mp k
  have := nonzero_up (x:=v) (y:=0)
  have q : up v 0 := by
    apply remove_common (high_add.mp hs).2 (high_add.mp hs).1
    simpa using e
  have z : v = 0 := by
    by_contra n
    simpa using this (card_pos.mpr n) q
  exact ne (by simp [z])

theorem extract (hs : High 1 s) (e : up s (a ::ₘ r)) (p : peak s < a)
    (k : Retains s (a ::ₘ r)) :
    ∃ u v, s = u+v ∧ High 1 u ∧ u.prod = a ∧ 2 ≤ card u ∧
      High 1 v ∧ up v r ∧ Retains v r := by
  unfold Retains at k
  simp only [small,filter_cons,p.not_ge,if_false,zero_add] at k
  let B := small (peak s) r
  let C := large (peak s) r
  have eq : B+C = r := plus _ _
  obtain ⟨z,hz⟩ := Multiset.le_iff_exists_add.mp (show B ≤ s from k)
  have h : up z (a ::ₘ C) := by
    rw [hz] at hs
    apply remove_common (high_add.mp hs).2 (high_add.mp hs).1
    rw [←hz,add_cons,eq]
    exact e
  obtain ⟨u,y,hy,hu,hv⟩ := isolate h
  have g : s = u+(B+y) := by rw [hz,hy];ac_rfl
  have H : High 1 u ∧ High 1 (B+y) := high_add.mp (g ▸ hs : High 1 (u+(B+y)))
  have le : u ≤ s := by rw [g]; exact Multiset.le_add_right _ _
  have n : 2 ≤ card u := by
    by_contra! m
    have h0 := up_same hu (by simp;omega)
    have ma : a ∈ u := by rw [h0];simp
    exact p.not_ge (le_peak (mem_of_le le ma))
  refine ⟨u,B+y,g,H.1,by simpa using up_prod hu,n,H.2,?_,?_⟩
  · simpa only [eq] using both (.refl : up B B) hv
  have l : B+y ≤ s := by rw [g];exact le_add_left _ _
  exact (lower_threshold (peak_le l) r).trans (show B ≤ B+y from Multiset.le_add_right _ _)

#print axioms extract
end Reverse

end
end FactorPoset.Filter
