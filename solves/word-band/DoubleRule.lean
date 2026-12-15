import Double
import Counting

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}

lemma point_eval {D : Finset Bag} (hr : r ∈ D) :
    ∑ t ∈ D, point r t * value t = value r := by
  simp [point,Finset.sum_ite_eq',hr]

theorem repeated_rule (hw : 1 < w) (hr : High 1 r) (hn : w ∉ r)
    (hd : Squarefree r.prod) (hc : Covered w r.prod) :
    value (w ::ₘ w ::ₘ r) + value (w*w ::ₘ r) = ∑ t ∈ separated w r, value t := by
  let D := cone (w ::ₘ w ::ₘ r)
  have rep : ∀ t : Bag, ∃ g : Bag → ℤ, t ∈ D →
      (∀ z, up (w ::ₘ r) z → ∑ y ∈ cone z, g y = if up (w ::ₘ z) t then 1 else 0) ∧
      g (w ::ₘ r) = coeff w r t := by
    intro t
    by_cases hu : t ∈ D
    · obtain ⟨g,hg⟩ := double_rep hw hr hn hd hc (mem_cone.mp hu)
      exact ⟨g,fun _ => hg⟩
    exact ⟨fun _ => 0,fun hm => (hu hm).elim⟩
  choose g hg using rep
  let f (y : Bag) := ∑ t ∈ D, g t y * value t
  have hf : f (w ::ₘ r) = 0 := by
    apply zeta_zero
    intro z hz
    unfold f
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl ?_).trans (marked_sum w (by simp) hz)
    intro t ht
    rw [←Finset.sum_mul,(hg t ht).1 z hz]
  have z : ∑ t ∈ D, coeff w r t * value t = 0 :=
    (Finset.sum_congr rfl (fun t ht => by rw [←(hg t ht).2])).trans hf
  have h1 : w ::ₘ w ::ₘ r ∈ D := mem_cone.mpr .refl
  have h2 : w*w ::ₘ r ∈ D := mem_cone.mpr (join w w r).reach
  simp only [coeff,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    point_eval h1,point_eval h2,ite_mul,one_mul,zero_mul,← Finset.sum_filter] at z
  exact sub_eq_zero.mp z

lemma words_fresh (hm : a ∉ r) :
    (a ::ₘ r).countPerms = (card r+1)*r.countPerms := by
  have h1 := count_head (mem_cons_self a r)
  simpa [count_eq_zero_of_notMem hm] using h1.symm

lemma all_orders (hn : r.Nodup) : r.countPerms = (card r).factorial := by
  induction r using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [nodup_cons] at hn
    rw [words_fresh hn.1,ih hn.2,card_cons,Nat.factorial_succ]

lemma split_value (hw : 1 < w) (hr : High 1 r) (hd : Squarefree r.prod)
    (hf : Free w r) (ht : t ∈ separated w r) :
    value t = (-1:ℤ)^(card r-1) * ((card r-1).factorial:ℤ) := by
  obtain ⟨a,b,s,rfl,rfl⟩ := separated_iff.mp ht
  have nd := (nodup_cons.mp (nodup_cons.mp (sf_nodup hr hd)).2).2
  have fs := free_tail (free_tail hf)
  have non : w*b ∉ s := fun m => fs _ m (dvd_mul_right _ _)
  simp only [high_cons] at hr
  have he : (a ::ₘ w*b ::ₘ s).prod = w*(a ::ₘ b ::ₘ s).prod := by
    simp only [prod_cons]; ring
  rw [guarded_value (hw.trans (grow hw hr.1)) (high_cons.mpr
    ⟨hw.trans (grow hw hr.2.1),hr.2.2⟩) (.inl (enlarged hw hr.1 he hd)),
      all_orders (nodup_cons.mpr ⟨non,nd⟩)]
  simp

#print axioms repeated_rule
end
end FactorPoset.Filter
