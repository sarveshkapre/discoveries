import RankCancel
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}

namespace Tree

def Apart (s t : Bag) : Prop := ∀ a ∈ s, a ∉ t

lemma apart_left (h : Apart (x+y) t) : Apart x t :=
  fun a ha => h a (by simp [ha])

lemma apart_right (h : Apart (x+y) t) : Apart y t :=
  fun a ha => h a (by simp [ha])

lemma twice_card (h : up s t) (hc : Apart s t) : 2*card t ≤ card s := by
  induction t using Multiset.induction_on generalizing s with
  | empty => simp
  | cons a r ih =>
    obtain ⟨u,v,rfl,p,q⟩ := isolate h
    have h1 : 2 ≤ card u := by
      by_contra! le
      have e := up_same p (by simp;omega)
      rw [e] at hc
      exact hc a (by simp) (by simp)
    have h2 := ih q (fun b m n => hc b (by simp [m]) (by simp [n]))
    rw [card_add,card_cons];omega

lemma strip_both (hw : 1<w) (hx : High 1 x) (hm : ∀ d ∈ x, d ≤ w)
    (ht : w ∉ t) (sz : card x ≤ card t + 2) :
    ∃ y v r : Bag, x = y+r ∧ t = v+r ∧ Apart y v ∧ Krow w t x = Krow w v y := by
  induction x using (measure Multiset.card).wf.induction generalizing t with
  | h x ih =>
    by_cases h : Apart x t
    · exact ⟨x,t,0,by simp,by simp,h,rfl⟩
    unfold Apart at h
    push Not at h
    obtain ⟨a,hx',ht'⟩ := h
    obtain ⟨u,rfl⟩ := exists_cons_of_mem hx'
    obtain ⟨v,rfl⟩ := exists_cons_of_mem ht'
    obtain ⟨ha,hu⟩ := high_cons.mp hx
    have lt := lt_of_le_of_ne (hm a (by simp)) (by rintro rfl;exact ht (by simp))
    have mu : ∀ d ∈ u, d ≤ w := fun d h => hm d (by simp [h])
    have mv : w ∉ v := fun h => ht (by simp [h])
    have size : card u ≤ card v + 2 := by simp only [card_cons] at sz;omega
    obtain ⟨y,z,r,e,f,g,p⟩ := ih u (by change card u < card (a ::ₘ u);simp) hu mu mv size
    exact ⟨y,z,a ::ₘ r,by rw [e,add_cons],by rw [f,add_cons],g,
      (rank_cancel hw hu mu mv size ha lt).trans p⟩

theorem bounded_core (hw : 1<w) (hx : High 1 x) (hm : ∀ d ∈ x, d ≤ w)
    (sz : card t + 2 = card x) (nz : Krow w t x ≠ 0) :
    ∃ y v r : Bag, x = y+r ∧ t = v+r ∧ Apart (w ::ₘ y) v ∧
      Krow w t x = Krow w v y ∧
      ((card y = 4 ∧ card v = 2) ∨ (card y = 5 ∧ card v = 3)) := by
  have ht := miss_mark hw hx (show t ≠ w ::ₘ x by intro e;rw [e,card_cons] at sz;omega) nz
  obtain ⟨y,v,r,rfl,rfl,g,k⟩ := strip_both hw hx hm ht (by omega)
  have a : Apart (w ::ₘ y) v := by
    intro i m n
    rcases mem_cons.mp m with rfl|h
    · exact ht (by simp [n])
    · exact g i h n
  have z : Krow w v y ≠ 0 := by rwa [←k]
  have f := twice_card (Krow_reach z) a
  rw [card_cons] at f
  simp only [card_add] at sz
  obtain ⟨b,c,s,_,_,e,_⟩ := competing hw (high_add.mp hx).1 z (by omega)
  have nf : 2 ≤ card v := by rw [e];simp
  exact ⟨y,v,r,rfl,rfl,a,k,by omega⟩

#print axioms bounded_core

end Tree

end
end FactorPoset.Filter
