import Signed
import Unique
import Spine

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p i j L : ℕ}

lemma cube_dvd (hw : 1<w) (ha : 1<a) (hp : p.Prime)
    (he : (a ::ₘ r).prod = w*p^3) (eq : a ≠ p) : ¬ w*a ∣ r.prod := by
  rintro ⟨k,hk⟩
  have dv : a*a ∣ p^3 := by
    refine ⟨k,?_⟩
    apply Nat.eq_of_mul_eq_mul_left (show 0<w by omega)
    rw [←he,prod_cons,hk]
    ring
  obtain ⟨j,_,e⟩ := (Nat.dvd_prime_pow hp).mp ((dvd_mul_right a a).trans dv)
  have le := Nat.le_of_dvd (pow_pos hp.pos 3) dv
  rw [e,←pow_add] at le
  have jj := (Nat.pow_le_pow_iff_right hp.one_lt).mp le
  have nz : j ≠ 0 := fun h => by simp [h] at e;omega
  exact eq (by rw [e,show j=1 by omega,pow_one])

theorem cube_term (hw : 1<w) (ha : 1<a) (hr : High 1 r) (hp : p.Prime)
    (he : (a ::ₘ r).prod = w*p^3) :
    value (w*a ::ₘ r) = (-1:ℤ)^card r * (r.countPerms:ℤ) -
      (if a=p then point (repeatedPair p w) (a ::ₘ r) else 0) := by
  have hw' := hw.trans (grow hw ha)
  by_cases eq : a=p
  · subst a
    rw [if_pos rfl]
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
      have v := one_value hw' ha ne 2
      have v' : value (w*p ::ₘ w*p ::ₘ p ::ₘ 0) = 1 := by
        rw [cons_swap (w*p) p 0,cons_swap (w*p) p]
        simpa [one,replicate_succ] using v
      have e : p ::ₘ w*p ::ₘ p ::ₘ 0 = repeatedPair p w := by
        rw [cons_swap (w*p) p];rfl
      rw [v',all_orders (by simp [ne]),point,if_pos e]
      norm_num [Nat.factorial]
    have ne : p ::ₘ r ≠ repeatedPair p w := by
      intro h
      have eq := congrArg (fun u : Bag => u.erase p) h
      simp only [repeatedPair,erase_cons_head] at eq
      exact mem (by rw [eq];simp)
    rw [point,if_neg ne,sub_zero]
    exact unique_value hw' hr mem hprod hp.squarefree
  rw [if_neg eq,sub_zero]
  apply guarded_value hw' hr
  left
  exact cube_dvd hw ha hp he eq

#print axioms cube_term
end
end FactorPoset.Filter
