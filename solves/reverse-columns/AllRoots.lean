import Deficit
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


lemma separate_copies (m : a ∈ t) (np : ¬ Nat.Prime a) :
    ∃ B C : Bag, B+C=t ∧ 0 < card B ∧
    (∀ x : Bag, count a t ≤ count a x → B ≤ x) ∧ spread C ≤ 2/3 * spread t := by
  let B := t.filter (Eq a)
  let C := t.filter (fun b => ¬a=b)
  have e : B+C=t := filter_add_not (Eq a) t
  have f : C ≤ t := by rw [←e];exact le_add_left _ _
  have u : (composites C).card < (composites t).card := by
    apply Finset.card_lt_card
    refine ⟨composites_mono f,fun g => ?_⟩
    have k : a ∈ composites t := Finset.mem_filter.mpr ⟨mem_toFinset.mpr m,np⟩
    have z : a ∈ C := mem_toFinset.mp (Finset.mem_filter.mp (g k)).1
    exact (mem_filter.mp z).2 rfl
  refine ⟨B,C,e,card_pos_iff_exists_mem.mpr ⟨a,mem_filter.mpr ⟨m,rfl⟩⟩,?_,?_⟩
  · intro x h
    apply le_iff_count.mpr
    intro b
    by_cases eq : a=b
    · subst b;simpa [B,count_filter] using h
    simp [B,eq]
  have bound : (3/2:ℝ)^((composites C).card+1) ≤ spread t :=
    pow_le_pow_right₀ (by norm_num) u
  rw [pow_succ] at bound
  unfold spread at *
  linarith

def RefineAll (t : Bag) (A : Finset Bag) := ∀ s : Bag, High 1 s → up s t → s ∈ A

/-- Repetitions of any one composite cost a single geometric factor. -/
theorem all_roots (t : Bag) (ht : High 1 t) :
    ∃ A, RefineAll t A ∧ total A ≤ spread t * load t := by
  induction t using (measure Multiset.card).wf.induction with
  | h t ih =>
    by_cases p : ∀ a ∈ t, Nat.Prime a
    · refine ⟨{t},fun s hs e => Finset.mem_singleton.mpr (rigid hs e p),?_⟩
      rw [total,Finset.sum_singleton]
      exact le_mul_of_one_le_left (lnonneg _) (one_le_pow₀ (by norm_num))
    push Not at p
    obtain ⟨a,m,np⟩ := p
    obtain ⟨B,C,e,l,hB,hC⟩ := separate_copies m np
    have q : card C < card t := by rw [←e,card_add];omega
    obtain ⟨hb,hc⟩ := high_add.mp (show High 1 (B+C) by rwa [e])
    obtain ⟨D,cd,bd⟩ := ih C q hc
    obtain ⟨r,f⟩ := exists_cons_of_mem m
    have hr : High 1 r := (high_cons.mp (show High 1 (a ::ₘ r) by rwa [←f])).2
    obtain ⟨E,ce,be⟩ := ih r (by change card r < card t;rw [f];simp) hr
    obtain ⟨F,cf,bf⟩ := one_root a
    refine ⟨attach {B} D ∪ attach F E,?_,?_⟩
    · intro x hx h
      by_cases g : count a t ≤ count a x
      · obtain ⟨v,rfl⟩ := Multiset.le_iff_exists_add.mp (hB x g)
        have hv := (high_add.mp hx).2
        have o : up v C := remove_common hv hb (by rw [e];exact h)
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(B,v),Finset.mem_product.mpr
          ⟨Finset.mem_singleton_self _,cd v hv o⟩,rfl⟩)
      rw [f] at h g
      rw [count_cons_self] at g
      obtain ⟨u,v,z,h1,h2,h3,h4,h5⟩ := forced_split hx h (by omega)
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(u,v),Finset.mem_product.mpr
        ⟨cf u h1 h2 h3,ce v h4 h5⟩,z.symm⟩)
    have left : total (attach {B} D) ≤ 2/3 * spread t * load t := by
      refine (combine _ _).trans ?_
      rw [show total {B} = load B by simp [total]]
      refine (mul_le_mul_of_nonneg_left
        (bd.trans (mul_le_mul_of_nonneg_right hC (lnonneg _))) (lnonneg B)).trans ?_
      rw [←show load B * load C = load t by rw [←ladd,e]]
      exact le_of_eq (by ring)
    have right : total (attach F E) ≤ 1/3 * spread t * load t := by
      have y : r ≤ t := by rw [f];exact le_cons_self _ _
      have z := be.trans (mul_le_mul_of_nonneg_right (spread_mono y) (lnonneg _))
      refine (combine _ _).trans ((mul_le_mul bf z (total_nonneg _)
        (div_nonneg (Tree.nonneg _) (by norm_num))).trans ?_)
      rw [f,lcons];exact le_of_eq (by ring)
    exact (union _ _).trans (by linarith)

#print axioms all_roots
end Reverse

end
end FactorPoset.Filter
