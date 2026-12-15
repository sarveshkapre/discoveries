import Rounded

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p i j L : ℕ}

def Extra (w p : ℕ) (t : Bag) : Prop :=
  w ∈ t ∧ w ∉ t.erase w ∧ Occurs p 1 w (t.erase w)

def prediction (w p : ℕ) (t : Bag) : ℤ :=
  (-1:ℤ)^(card t-1) * ((average t:ℤ) + if Extra w p t then 1 else 0)

lemma present (hw : 1<w) (hp : p.Prime) (hx : High 1 x) (he : x.prod = w*p^3) :
    value (w ::ₘ x) = prediction w p (w ::ₘ x) := by
  by_cases h : w ∈ x
  · have no : ¬Extra w p (w ::ₘ x) := by simp [Extra,h]
    rw [prediction,if_neg no,add_zero,←expected]
    obtain ⟨r,rfl⟩ := exists_cons_of_mem h
    rw [prod_cons] at he
    obtain ⟨A,B,C⟩ := expected_table hw hp
    rcases cube_factor hp (high_cons.mp hx).2
        (Nat.eq_of_mul_eq_mul_left (show 0<w by omega) he) with rfl|rfl|rfl
    · exact A
    · exact B
    · exact C
  rw [cube_formula hw hx h he hp,prediction,average_fresh h,card_cons,Nat.add_sub_cancel]
  simp [Extra,h]

lemma absorbed (hw : 1<w) (ha : 1<a) (hr : High 1 r) (hp : p.Prime)
    (he : (a ::ₘ r).prod = w*p^3) :
    value (w*a ::ₘ r) = expected (w*a ::ₘ r) := by
  have big := hw.trans (grow hw ha)
  by_cases eq : a=p
  · subst a
    have hprod : r.prod = w*p*p := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [←prod_cons,he]
      ring
    by_cases mem : w*p ∈ r
    · obtain ⟨s,rfl⟩ := exists_cons_of_mem mem
      rw [prod_cons] at hprod
      have hs := sole_prime hp (high_cons.mp hr).2 (Nat.eq_of_mul_eq_mul_left (by omega) hprod)
      subst s
      have ne := (bigger hw ha).ne'
      rw [cons_swap (w*p) p 0,cons_swap (w*p) p,expected_fresh (by simp [ne.symm])]
      have e : (w*p ::ₘ w*p ::ₘ (0:Bag)).countPerms = 1 := by
        simpa [replicate_succ] using equal_words (w*p) 2
      rw [e,card_cons,card_cons,card_zero]
      simpa [one,replicate_succ] using one_value big ha ne 2
    rw [expected_fresh mem]
    exact unique_value big hr mem hprod hp.squarefree
  have nd := cube_dvd hw ha hp he eq
  rw [expected_fresh (fun hm => nd (dvd_prod hm))]
  exact guarded_value big hr (.inl nd)

lemma expected_le (hr : High 1 r) : |expected (w ::ₘ r)| ≤ (r.prod:ℤ)^2 := by
  have n : (w ::ₘ r).countPerms ≤ card (w ::ₘ r) * r.countPerms := by
    have h := count_head (mem_cons_self w r)
    rw [erase_cons_head,count_cons_self] at h
    rw [h]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have g := Nat.div_le_div_right (c:=card (w ::ₘ r)) n
  rw [Nat.mul_div_cancel_left _ (by simp)] at g
  rw [expected,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,Nat.abs_cast,average]
  exact_mod_cast g.trans (perms_sq hr)

theorem cube_cone (hw : 1<w) (hp : p.Prime) (hx : High 1 x)
    (he : x.prod = w*p^3) (hu : up (w ::ₘ x) t) :
    value t = prediction w p t ∧ |value t| ≤ (x.prod:ℤ)^2 := by
  have ht := high_mono (high_cons.mpr ⟨hw,hx⟩) hu
  by_cases h : w ∈ t
  · obtain ⟨y,rfl⟩ := exists_cons_of_mem h
    have hprod := up_prod hu
    rw [prod_cons,prod_cons] at hprod
    have ey := Nat.eq_of_mul_eq_mul_left (show 0<w by omega) hprod
    rw [ey] at he ⊢
    exact ⟨present hw hp (high_cons.mp ht).2 he,cube_bound hw hp (high_cons.mp ht).2 he⟩
  have no : ¬Extra w p t := fun e => h e.1
  rw [prediction,if_neg no,add_zero,←expected]
  rcases peel hu with ⟨r,_,rfl⟩ | ⟨a,r,hg,rfl⟩
  · exact (h (mem_cons_self ..)).elim
  obtain ⟨ha,hr⟩ := high_cons.mp (high_mono hx hg)
  have e := absorbed hw ha hr hp ((up_prod hg).symm.trans he)
  refine ⟨e,?_⟩
  rw [e]
  apply (expected_le hr).trans
  apply pow_le_pow_left₀ (by positivity)
  rw [up_prod hg,prod_cons]
  exact_mod_cast Nat.le_mul_of_pos_left r.prod (show 0<a by omega)

#print axioms present
#print axioms absorbed
#print axioms cube_cone
end
end FactorPoset.Filter
