import PairSets
import SumRule

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}

def coeff (w : ℕ) (r t : Bag) : ℤ :=
  point (w ::ₘ w ::ₘ r) t + point (w*w ::ₘ r) t - (if splits w r t then 1 else 0)

lemma no_coin (hf : Free w r) (ht : w ∉ w*a ::ₘ w*b ::ₘ s) :
    w ::ₘ r ≠ a ::ₘ w*b ::ₘ s := by
  intro e
  rcases cons_eq_cons.mp e with ⟨_,rfl⟩|⟨_,g,_,h⟩
  · exact hf _ (mem_cons_self _ _) (dvd_mul_right _ _)
  exact ht (mem_cons_of_mem (by rw [h];simp))

lemma double_rep (hw : 1 < w) (hr : High 1 r) (hn : w ∉ r)
    (hd : Squarefree r.prod) (hc : Covered w r.prod) (u : up (w ::ₘ w ::ₘ r) t) :
    ∃ g : Bag → ℤ, (∀ z, up (w ::ₘ r) z →
      ∑ y ∈ cone z, g y = if up (w ::ₘ z) t then 1 else 0) ∧ g (w ::ₘ r) = coeff w r t := by
  have hx := high_cons.mpr ⟨hw,hr⟩
  have hf := entries hr hd hc hn
  by_cases ht : w ∈ t
  · have no : ¬ splits w r t := fun m => split_absent hw hr hn m ht
    have ne : t ≠ w*w ::ₘ r := fun e => by
      rw [e] at ht
      exact hn ((mem_cons.mp ht).resolve_left (grow hw hw).ne)
    obtain ⟨s,rfl⟩ := exists_cons_of_mem ht
    refine ⟨point s,?_,?_⟩
    · intro z hz
      rw [point_sum]
      exact if_congr ⟨fun h => stay h _,cancel_common (by omega) (high_mono hx hz)⟩ rfl rfl
    · simp only [coeff,point,if_neg no,if_neg ne,add_zero,sub_zero,cons_inj_right]
      exact if_congr eq_comm rfl rfl
  have ne : t ≠ w ::ₘ w ::ₘ r := fun e => ht (by rw [e];simp)
  rcases peel u with ⟨_,_,rfl⟩|⟨a,s,hu,rfl⟩
  · exact (ht (by simp)).elim
  have ha := (high_cons.mp (high_mono hx hu)).1
  by_cases fs : Free w s
  · refine ⟨point (a ::ₘ s),?_,?_⟩
    · intro z _
      rw [point_sum]
      exact if_congr (single_path hw ht fs).symm rfl rfl
    · simp only [coeff,point,if_neg (single_no fs),if_neg ne,zero_add,sub_zero]
      refine if_congr ⟨?_,?_⟩ rfl rfl
      · intro e
        rcases cons_eq_cons.mp e with ⟨rfl,rfl⟩|⟨_,g,_,rfl⟩
        · rfl
        · exact (ht (by simp)).elim
      · intro e
        rcases cons_eq_cons.mp e with ⟨hprod,rfl⟩|⟨_,g,rfl,_⟩
        · rw [Nat.eq_of_mul_eq_mul_left (show 0<w by omega) hprod]
        · exact (fs _ (mem_cons_self _ _) (dvd_mul_right _ _)).elim
  unfold Free at fs
  push Not at fs
  obtain ⟨c,hm,b,rfl⟩ := fs
  obtain ⟨y,rfl⟩ := exists_cons_of_mem hm
  have eq : r.prod = a * (b * y.prod) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < w by omega)
    rw [←prod_cons,up_prod hu,prod_cons,prod_cons]
    ring
  have cop := Nat.coprime_of_squarefree_mul (eq ▸ hd : Squarefree (a * (b * y.prod)))
  have fy := remaining_free hc ha eq cop
  let A := a ::ₘ w*b ::ₘ y
  let B := b ::ₘ w*a ::ₘ y
  let C := w ::ₘ a ::ₘ b ::ₘ y
  refine ⟨fun v => point A v + point B v - point C v,?_,?_⟩
  · intro z hz
    rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,point_sum,point_sum,point_sum,
      if_congr (double_path hw ht fy) rfl rfl,
      if_congr (overlap hw (high_mono hx hz) cop).symm rfl rfl]
    unfold A B
    split_ifs <;> first | decide | tauto
  · have nA : w ::ₘ r ≠ A := no_coin hf ht
    have nB : w ::ₘ r ≠ B := no_coin hf (by rw [cons_swap (w*b)];exact ht)
    have dn : w*a ::ₘ w*b ::ₘ y ≠ w*w ::ₘ r :=
      fun e => single_no hf (s:=a ::ₘ b ::ₘ y) ⟨_,_,_,rfl,e.symm⟩
    simp only [coeff,point,if_neg nA,if_neg nB,if_neg ne,if_neg dn,zero_add,C,cons_inj_right]
    rw [if_congr (read_pair hw fy) rfl rfl]

#print axioms double_rep
end
end FactorPoset.Filter
