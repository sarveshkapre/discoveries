import RankThree
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


def Safe (s t : Bag) := Ordinary s t ∨ Exchange s t

lemma retained_big (hm : ∀ d ∈ x, d ≤ w)
    (sub : r ≤ x) (e : t = v + r) (h : High w v) : Retains (w ::ₘ x) t := by
  have z : v.filter (· ≤ w) = 0 := Multiset.filter_eq_nil.mpr fun _ m => (h _ m).not_ge
  rw [Retains,top_peak hm,e,Bundles.small,Multiset.filter_add,z,zero_add]
  exact (filter_le _ _).trans (sub.trans (le_cons_self _ _))

lemma through_two (hw : 1 < w) (hx : High 1 x) (hm : ∀ d ∈ x, d ≤ w)
    (k : coeff (w ::ₘ x) t = Krow w t x) (nz : Krow w t x ≠ 0)
    (sz : card t = card x ∨ card t + 1 = card x) : Ordinary (w ::ₘ x) t := by
  have p : (1:ℝ) ≤ 2^(card (w ::ₘ x) - card t) := one_le_pow₀ (by norm_num)
  rcases sz with h|h
  · obtain ⟨q,a,m,e⟩ := immediate hw hx h nz
    refine ⟨retained_big hm (erase_le a x) (v:=w*a ::ₘ 0)
      (by simp [e,plug]) (by simpa [High] using grow hw (hx a m)),?_⟩
    rw [k,q,Int.cast_one,abs_one]
    exact p
  obtain ⟨a,b,r,ha,ab,_,s,e,q⟩ := two_shape hw hx hm h nz
  have sub : r ≤ x := by rw [s];exact (le_cons_self _ _).trans ((le_cons_self _ _).trans (le_cons_self _ _))
  refine ⟨retained_big hm sub (v:=w*a ::ₘ w*b ::ₘ 0) (by simp [e])
    (by simp [High,grow hw ha,grow hw (ha.trans ab)]),?_⟩
  simpa only [k,q,Int.cast_neg,Int.cast_one,abs_neg,abs_one] using p

lemma through_three (hw : 1 < w) (hx : High 1 x) (hm : ∀ d ∈ x, d ≤ w)
    (k : coeff (w ::ₘ x) t = Krow w t x) (nz : Krow w t x ≠ 0)
    (sz : card t + 2 = card x) : Safe (w ::ₘ x) t := by
  have nt := miss_mark hw hx (show t ≠ w ::ₘ x by intro e;rw [e,card_cons] at sz;omega) nz
  obtain ⟨y,v,r,g,f,ap,l,co⟩ := bounded_core hw hx hm sz nz
  have hy := (high_add.mp (show High 1 (y+r) by rwa [←g])).1
  have nk : Krow w v y ≠ 0 := by rwa [←l]
  have fee : |(coeff (w ::ₘ x) t:ℝ)| ≤ (2:ℝ)^(card (w ::ₘ x) - card t) := by
    rw [k,l,card_cons,show card x+1-card t = 3 by omega]
    norm_num
    exact rank_bound hw hy ap co nk
  by_cases big : High w v
  · exact Or.inl ⟨retained_big hm (by rw [g];exact le_add_left _ _) f big,fee⟩
  obtain ⟨a,b,z,ha,ab,e,u,p⟩ := competing hw hy nk (by omega)
  have va := grow hw ha
  have vb := grow hw (ha.trans ab)
  unfold High at big
  push Not at big
  obtain ⟨i,m,sm⟩ := big
  have mi : i ∈ z := by rw [e] at m;simp only [mem_cons] at m;exact (m.resolve_left (by omega)).resolve_left (by omega)
  obtain ⟨d,rfl⟩ := exists_cons_of_mem mi
  have d0 : d = 0 := by
    have len : card v ≤ 3 := by omega
    rw [e,card_cons,card_cons,card_cons] at len
    exact card_eq_zero.mp (by omega)
  subst d
  have h : i < w := lt_of_le_of_ne sm (by intro q;subst i;exact nt (by simp [f,m]))
  have hr : Below w r := by
    intro d md
    exact lt_of_le_of_ne (hm _ (by simp [g,md])) (by intro q;subst d;exact nt (by simp [f,md]))
  have hi := high_mono hy u i (by simp)
  have p1 := maxima hw ha ab h hr
  have len : card y = 5 := by rw [e] at co;simp at co;omega
  rw [e] at nk l f
  obtain ⟨sg,c,d,j,bc,ad,cj,dj,ty⟩ := cross_core hw ha ab hy len
    (fun m => ap _ (mem_cons_of_mem m) (by simp [e]))
    (fun m => ap _ (mem_cons_of_mem m) (by simp [e]))
    (fun m => ap _ (mem_cons_of_mem m) (by simp [e])) hi h u p nk
  have et : t = output w a b i r := by simp [f,output]
  refine Or.inr ⟨w,a,b,c,d,i,j,r,by simp [g,ty,supply],et,by rw [et];exact p1.1,
    by rw [et];exact p1.2,bc,ad,cj,dj,?_⟩
  change Krow w (w*a ::ₘ w*b ::ₘ i ::ₘ 0) y = -1 at sg
  rw [k,l,sg];norm_num

theorem short_safe (hs : High 1 s) (ne : s ≠ 0) (nz : coeff s t ≠ 0)
    (sz : card s ≤ card t+3) : Safe s t := by
  obtain ⟨u,d⟩ := reaches ne nz
  have h : card t < card s := lt_of_not_ge fun g => d (up_same u g)
  let w := peak s
  have H : ∃ w x, s = w ::ₘ x ∧ ∀ a ∈ x, a ≤ w :=
    ⟨w,s.erase w,(cons_erase (top_mem ne)).symm,fun _ m => le_peak (mem_of_mem_erase m)⟩
  obtain ⟨b,x,rfl,m⟩ := H
  obtain ⟨hb,hx⟩ := high_cons.mp hs
  have eq := coeff_eq m d
  rw [eq] at nz
  rw [card_cons] at sz h
  by_cases e : card t+2=card x
  · exact through_three hb hx m eq nz e
  exact Or.inl (through_two hb hx m eq nz (by omega))

#print axioms short_safe
end Reverse

end
end FactorPoset.Filter
