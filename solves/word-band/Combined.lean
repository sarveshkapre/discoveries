import Splits
import Signed
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p q i j L : ℕ}


lemma product_ne_prime (hw : 1<w) (ha : 1<a) (hq : q.Prime) : w*a ≠ q := by
  intro e
  have f := ((Nat.dvd_prime hq).mp (show w ∣ q from ⟨a,e.symm⟩)).resolve_left hw.ne'
  exact (grow hw ha).ne (f.trans e.symm)

lemma cross_dvd (hw : 1<w) (ha : 1<a) (hp : p.Prime) (hq : q.Prime)
    (he : (a ::ₘ r).prod = w*(p^2*q)) (eq : a ≠ p) : ¬ w*a ∣ r.prod := by
  rintro ⟨k,hk⟩
  have e : p^2*q = a*(a*k) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<w by omega)
    rw [←he,prod_cons,hk]
    ring
  have qa : q ∣ a*k := by
    rcases hq.dvd_mul.mp (show q ∣ a*(a*k) by rw [←e];exact dvd_mul_left ..) with h|h
    · exact dvd_mul_of_dvd_left h k
    exact h
  obtain ⟨b,hb⟩ := qa
  have ad : a ∣ p^2 := by
    refine ⟨b, Nat.eq_of_mul_eq_mul_right hq.pos ?_⟩
    rw [e,hb];ring
  have ea := (divides_square hp ha ad).resolve_left eq
  rw [ea] at e
  have pq : p^2 ∣ q := ⟨k,Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) e⟩
  have e2 := ((Nat.dvd_prime hq).mp pq).resolve_left (one_lt_pow₀ hp.one_lt (by decide : 2≠0)).ne'
  exact product_ne_prime hp.one_lt hp.one_lt hq (by rw [←sq];exact e2)

theorem cross_term (hw : 1<w) (ha : 1<a) (hr : High 1 r) (hp : p.Prime) (hq : q.Prime)
    (he : (a ::ₘ r).prod = w*(p^2*q)) :
    value (w*a ::ₘ r) = (-1:ℤ)^card r * (r.countPerms:ℤ) -
      (if a=p then point (central p q w) (a ::ₘ r) else 0) := by
  have hw' := hw.trans (grow hw ha)
  by_cases eq : a=p
  · subst a
    rw [if_pos rfl]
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
      have v := one_value hw' hq.one_lt ne 2
      have v' : value (w*p ::ₘ w*p ::ₘ q ::ₘ 0) = 1 := by
        rw [cons_swap (w*p) q 0,cons_swap (w*p) q]
        simpa [one,replicate_succ] using v
      have e : p ::ₘ w*p ::ₘ q ::ₘ 0 = central p q w := by
        rw [cons_swap (w*p) q];rfl
      rw [v',all_orders (by simp [ne]),point,if_pos e]
      norm_num [Nat.factorial]
    have ne : p ::ₘ r ≠ central p q w := by
      intro h
      have eq := congrArg (fun u : Bag => u.erase p) h
      simp only [central,erase_cons_head] at eq
      exact mem (by rw [eq];simp)
    rw [point,if_neg ne,sub_zero]
    exact unique_value hw' hr mem hprod hq.squarefree
  rw [if_neg eq,sub_zero]
  apply guarded_value hw' hr
  left
  exact cross_dvd hw ha hp hq he eq


#print axioms cross_term
end
end FactorPoset.Filter
