import Cascade
import Destinations
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p q i j L : ℕ}


def rival (p q w : ℕ) : Bag := w*p ::ₘ w*(p*q) ::ₘ 0

lemma miss_p (hp : p.Prime) (hq : q.Prime) (ne : p≠q) : ¬ q ∣ p :=
  fun h => ne ((Nat.dvd_prime hp).mp h |>.resolve_left hq.ne_one).symm

lemma oriented (hw : 1<w) (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (hx : High 1 x) (h : w ∉ x) (hb : 1<b) (hr : High 1 r)
    (ht : w ∉ w*a ::ₘ w*b ::ₘ r) (u : up (w ::ₘ x) (w*a ::ₘ w*b ::ₘ r))
    (eq : p^2*q = a*(b*r.prod)) (dv : q ∣ a)
    (nr : w*a ::ₘ w*b ::ₘ r ≠ rival p q w) :
    ∃ f, Represents w x (w*a ::ₘ w*b ::ₘ r) f := by
  obtain ⟨c,rfl⟩ := dv
  have e : p^2 = c*(b*r.prod) := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    rw [mul_comm q (p^2),eq,mul_assoc]
  have pos : 0<c := Nat.pos_of_dvd_of_pos (show c ∣ p^2 from ⟨_,e⟩) (pow_pos hp.pos 2)
  by_cases hc : c=1
  · subst c
    rw [mul_one] at ht u ⊢
    rw [one_mul] at e
    have cop : q.Coprime (b*r.prod) := by
      rw [←e]
      exact (hq.coprime_iff_not_dvd.mpr (miss_p hp hq ne)).pow_right _
    apply two_points hw hx h hq.one_lt ht _ cop u
    intro a hm wa
    have dvp : b ∣ p^2 := ⟨_,e⟩
    rcases divides_square hp hb dvp with eb|eb
    · subst b
      rw [sq] at e
      have er := Nat.eq_of_mul_eq_mul_left hp.pos e
      have ep := ((Nat.dvd_prime hp).mp (show w ∣ p by rw [er];exact wa.trans (dvd_prod hm))).resolve_left hw.ne'
      have ea := ((Nat.dvd_prime hp).mp (show a ∣ p by rw [er];exact dvd_prod hm)).resolve_left (hr _ hm).ne'
      exact ht (mem_cons_of_mem (mem_cons_of_mem (by rwa [ep,←ea])))
    · subst b
      have er : r.prod = 1 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by simpa using e.symm)
      rw [one_factor hr er] at hm
      exact notMem_zero _ hm
  obtain ⟨ec,eb,er⟩ := both_equal hp (by omega) hb e
  exact (nr (by rw [ec,eb,one_factor hr er,mul_comm q p,cons_swap];rfl)).elim

lemma two_rivals (hw : 1<w) (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (hx : High 1 x) (h : w ∉ x) (ha : 1<a) (hb : 1<b) (hr : High 1 r)
    (ht : w ∉ w*a ::ₘ w*b ::ₘ r) (u : up (w ::ₘ x) (w*a ::ₘ w*b ::ₘ r))
    (eq : p^2*q = a*(b*r.prod)) (diff : a ≠ b)
    (nr : w*a ::ₘ w*b ::ₘ r ≠ rival p q w) :
    ∃ f, Represents w x (w*a ::ₘ w*b ::ₘ r) f := by
  have d : q ∣ a*(b*r.prod) := by rw [←eq];exact dvd_mul_left ..
  rcases hq.dvd_mul.mp d with d|d
  · exact oriented hw hp hq ne hx h hb hr ht u eq d nr
  rcases hq.dvd_mul.mp d with d|⟨m,em⟩
  · rw [cons_swap (w*a)] at ht u nr ⊢
    exact oriented hw hp hq ne hx h ha hr ht u (eq.trans (mul_left_comm ..)) d nr
  have e : p^2 = a*(b*m) := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    rw [mul_comm q (p^2),eq,em];ring
  have ad : a ∣ p^2 := ⟨_,e⟩
  rcases divides_square hp ha ad with ea|ea
  · subst a
    rw [sq] at e
    exact (diff (((Nat.dvd_prime hp).mp ⟨m,Nat.eq_of_mul_eq_mul_left hp.pos e⟩).resolve_left hb.ne').symm).elim
  · subst a
    have g : b*m = 1 := Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by simpa using e.symm)
    exact (hb.ne' (Nat.eq_one_of_dvd_one ⟨m,g.symm⟩)).elim

#print axioms two_rivals
end
end FactorPoset.Filter
