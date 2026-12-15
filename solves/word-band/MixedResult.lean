import Translate
import Distinct
import Whole
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p q i j L : ℕ}


def Special (w p q : ℕ) (t : Bag) : Prop :=
  w ∈ t ∧ w ∉ t.erase w ∧ Tracks (t.erase w) p q 1 0 w

def answer (t : Bag) (P : Prop) : ℤ :=
  (-1:ℤ)^(card t - 1)*((average t:ℤ) + if P then 1 else 0)

lemma mixed_absorbed (hw : 1<w) (ha : 1<a) (hr : High 1 r) (hp : p.Prime) (hq : q.Prime)
    (he : (a ::ₘ r).prod = w*(p^2*q)) :
    value (w*a ::ₘ r) = expected (w*a ::ₘ r) := by
  have big := hw.trans (grow hw ha)
  by_cases eq : a=p
  · subst a
    have hprod : r.prod = w*p*q := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      rw [←prod_cons,he]
      ring
    by_cases mem : w*p ∈ r
    · obtain ⟨s,rfl⟩ := exists_cons_of_mem mem
      rw [prod_cons] at hprod
      have hs := sole_prime hq (high_cons.mp hr).2 (Nat.eq_of_mul_eq_mul_left (by omega) hprod)
      subst s
      have ne := product_ne_prime hw ha hq
      rw [cons_swap (w*p) q 0,cons_swap (w*p) q,expected_fresh (by simp [ne.symm])]
      have e : (w*p ::ₘ w*p ::ₘ (0:Bag)).countPerms = 1 := by
        simpa [replicate_succ] using equal_words (w*p) 2
      rw [e,card_cons,card_cons,card_zero]
      simpa [one,replicate_succ] using one_value big hq.one_lt ne 2
    rw [expected_fresh mem]
    exact unique_value big hr mem hprod hq.squarefree
  have nd := cross_dvd hw ha hp hq he eq
  rw [expected_fresh (fun hm => nd (dvd_prod hm))]
  exact guarded_value big hr (.inl nd)


theorem mixed_value (hw : 1<w) (hp : p.Prime) (hq : q.Prime) (ne : p≠q) (ht : High 1 t)
    (he : t.prod = w^2*(p^2*q)) (hm : ∃ a ∈ t, w ∣ a) :
    value t = answer t (Special w p q t) := by
  by_cases h : w ∈ t
  · obtain ⟨x,rfl⟩ := exists_cons_of_mem h
    rw [prod_cons,sq,mul_assoc] at he
    have ex := Nat.eq_of_mul_eq_mul_left (show 0<w by omega) he
    have hx := (high_cons.mp ht).2
    by_cases rep : w ∈ x
    · have no : ¬ Special w p q (w ::ₘ x) := by simp [Special,rep]
      rw [answer,if_neg no,add_zero,←expected]
      obtain ⟨r,rfl⟩ := exists_cons_of_mem rep
      rw [prod_cons] at ex
      exact repeat_cross hw hp hq ne (high_cons.mp hx).2 (Nat.eq_of_mul_eq_mul_left (by omega) ex)
    rw [mixed_formula hw hx rep ex hp hq ne,answer,average_fresh rep,card_cons,Nat.add_sub_cancel]
    simp [Special,rep]
  obtain ⟨b,hb,a,rfl⟩ := hm
  obtain ⟨r,rfl⟩ := exists_cons_of_mem hb
  have ha : 1<a := by
    by_contra! g
    interval_cases a
    · have := (high_cons.mp ht).1;simp at this
    · simp at h
  rw [prod_cons,sq,mul_assoc,mul_assoc] at he
  have no : ¬Special w p q (w*a ::ₘ r) := fun e => h e.1
  rw [answer,if_neg no,add_zero,←expected]
  exact mixed_absorbed hw ha (high_cons.mp ht).2 hp hq
    (by rw [prod_cons];exact Nat.eq_of_mul_eq_mul_left (by omega) he)

#print axioms mixed_value
end
end FactorPoset.Filter
