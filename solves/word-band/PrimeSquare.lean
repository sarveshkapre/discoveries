import Unique

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}

variable {p : ℕ}

lemma divides_square (hp : p.Prime) (ha : 1 < a) (h : a ∣ p^2) : a = p ∨ a = p^2 := by
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp h
  interval_cases i <;> simp_all

lemma both_equal (hp : p.Prime) (ha : 1 < a) (hb : 1 < b)
    (e : p^2 = a*(b*r.prod)) : a = p ∧ b = p ∧ r.prod = 1 := by
  have d : a ∣ p^2 := by rw [e]; exact dvd_mul_right _ _
  rcases divides_square hp ha d with ha'|ha'
  · subst a
    rw [sq] at e
    have eq := Nat.eq_of_mul_eq_mul_left hp.pos e
    have dv : b ∣ p := ⟨r.prod,eq⟩
    have bq := ((Nat.dvd_prime hp).mp dv).resolve_left (ne_of_gt hb)
    subst b
    exact ⟨rfl,rfl,Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using eq.symm : p*r.prod = p*1)⟩
  · subst a
    have eq : b*r.prod = 1 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by simpa using e.symm)
    have db : b ∣ 1 := ⟨r.prod,eq.symm⟩
    exact (ne_of_gt hb (Nat.eq_one_of_dvd_one db)).elim

lemma one_factor (hx : High 1 x) (he : x.prod = 1) : x = 0 := by
  induction x using Multiset.induction_on with
  | empty => rfl
  | cons a x _ =>
    have d : a ∣ 1 := he ▸ dvd_prod (mem_cons_self a x)
    exact (ne_of_gt (high_cons.mp hx).1 (Nat.eq_one_of_dvd_one d)).elim

theorem square_fiber (hw : 1 < w) (hx : High 1 x) (h : w ∉ x)
    (he : x.prod = w*p^2) (hp : p.Prime)
    (u : up (w ::ₘ x) t) : ∃ g, Represents w x t g := by
  by_cases ht : w ∈ t
  · obtain ⟨r,rfl⟩ := exists_cons_of_mem ht
    refine ⟨point r,?_,?_⟩
    · intro z hz
      rw [point_sum]
      exact if_congr ⟨fun h => stay h _,cancel_common (by omega) (high_mono hx hz)⟩ rfl rfl
    · exact if_congr (fan_marked hw hx h).symm rfl rfl
  rcases peel u with ⟨_,_,rfl⟩ | ⟨a,s,hu,rfl⟩
  · exact (ht (by simp)).elim
  have ha := (high_cons.mp (high_mono hx hu)).1
  refine ⟨point (a ::ₘ s),?_,?_⟩
  · intro z _
    rw [point_sum]
    refine if_congr ?_ rfl rfl
    by_cases hs : Free w s
    · exact (single_path hw ht hs).symm
    unfold Free at hs
    push Not at hs
    obtain ⟨c,hm,b,rfl⟩ := hs
    obtain ⟨r,rfl⟩ := exists_cons_of_mem hm
    have hs := (high_cons.mp (high_mono hx hu)).2
    have hb : 1 < b := by
      by_contra! le
      interval_cases b
      · simp at hs
      · exact ht (by simp)
    have eq : p^2 = a * (b * r.prod) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < w by omega)
      rw [←he,up_prod hu,prod_cons,prod_cons]
      ring
    obtain ⟨rfl,be,pr⟩ := both_equal hp ha hb eq
    subst b
    have ez := one_factor (high_cons.mp hs).2 pr
    subst r
    rw [double_path hw ht (by simp [Free]),or_self]
  · have e : card x = card (w*a ::ₘ s) ↔ x = a ::ₘ s := by
      refine ⟨fun he => up_same hu (by simp at he ⊢;omega),?_⟩
      rintro rfl; simp
    exact if_congr ((fan_bare hx ht u).trans e).symm rfl rfl
end
end FactorPoset.Filter
