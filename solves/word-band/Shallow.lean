import IntegerPart
import SquareWord
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p q i j L : ℕ}


lemma steps_three (hx : High 1 x) (hw : 1<w) (hp : p.Prime) (hq : q.Prime)
    (he : x.prod = w*(p^2*q)) : x.countPerms < 7*w^2 := by
  let s : Bag := p ::ₘ p ::ₘ q ::ₘ 0
  have hs : ∀ a ∈ s, Nat.Prime a := by
    intro a h
    simp [s] at h
    rcases h with rfl|rfl <;> assumption
  have h : 1*x.prod = w*s.prod := by simp [s,he,sq,mul_assoc]
  obtain ⟨y,hy,le,_,g⟩ := strip_primes hw hx hs h
  have size : card s = 3 := by simp [s]
  rw [size,Nat.ascFactorial_succ,Nat.ascFactorial_succ,Nat.ascFactorial_succ,Nat.ascFactorial_zero,
    mul_one,add_zero,←mul_assoc] at g
  exact (g.trans_lt (three_slots hy)).trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2))

lemma steps_two (hx : High 1 x) (hw : 1<w) (hp : p.Prime) (he : x.prod = w*p^2) :
    3*x.countPerms < 7*w^2 := by
  let s : Bag := p ::ₘ p ::ₘ 0
  have hs : ∀ a ∈ s, Nat.Prime a := by simpa [s] using hp
  have h : 1*x.prod = w*s.prod := by simp [s,he,sq]
  obtain ⟨y,hy,le,_,g⟩ := strip_primes hw hx hs h
  have size : card s = 2 := by simp [s]
  rw [size,Nat.ascFactorial_succ,Nat.ascFactorial_succ,Nat.ascFactorial_zero,
    mul_one,add_zero] at g
  have h' := Nat.mul_le_mul (show 3 ≤ card y + 3 by omega) g
  rw [←mul_assoc,←mul_assoc] at h'
  exact (h'.trans_lt (three_slots hy)).trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le 2))

lemma square_absent (hw : 1<w) (ha : 1<a) (hr : High 1 r) (hp : p.Prime)
    (he : (a ::ₘ r).prod = w*p^2) (h2 : ¬ConstantPair (w*a ::ₘ r)) :
    Fits (w*a ::ₘ r) := by
  have miss : w*a ∉ r := by
    intro h
    obtain ⟨s,rfl⟩ := exists_cons_of_mem h
    have eq : p^2 = a*(a*s.prod) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0<w by omega)
      rw [←he,prod_cons,prod_cons];ring
    obtain ⟨_,_,e⟩ := both_equal hp ha ha eq
    exact h2 ⟨w*a,by rw [one_factor (high_cons.mp hr).2 e]⟩
  rw [Fits,expected_fresh miss]
  exact once_attached hw ha hr hp he

theorem square_round (hw : 1<w) (hp : p.Prime) (ht : High 1 t)
    (he : t.prod = w^2*p^2) (hm : ∃ a ∈ t, w ∣ a) :
    value t = answer t (ConstantPair t) := by
  by_cases pair : ConstantPair t
  · rw [answer,if_pos pair]
    obtain ⟨a,rfl⟩ := pair
    simpa only [answer,if_true] using pair_exact a
  rw [answer,if_neg pair,add_zero,←expected]
  by_cases h : w ∈ t
  · obtain ⟨x,rfl⟩ := exists_cons_of_mem h
    rw [prod_cons,sq w,mul_assoc] at he
    have ex := Nat.eq_of_mul_eq_mul_left (show 0<w by omega) he
    have hx := (high_cons.mp ht).2
    by_cases rep : w ∈ x
    · obtain ⟨r,rfl⟩ := exists_cons_of_mem rep
      rw [prod_cons] at ex
      obtain ⟨A,B⟩ := two_all hw hp
      rcases square_factor hp (high_cons.mp hx).2 (Nat.eq_of_mul_eq_mul_left (by omega) ex)
        with rfl|rfl
      · exact A
      · exact B
    rw [expected_fresh rep]
    exact square_word hw hx rep ex hp
  obtain ⟨b,hb,a,rfl⟩ := hm
  obtain ⟨r,rfl⟩ := exists_cons_of_mem hb
  have ha : 1<a := by
    by_contra! g
    interval_cases a
    · have := (high_cons.mp ht).1;simp at this
    · simp at h
  rw [prod_cons,sq w,mul_assoc,mul_assoc] at he
  exact square_absent hw ha (high_cons.mp ht).2 hp
    (by rw [prod_cons];exact Nat.eq_of_mul_eq_mul_left (by omega) he) pair

#print axioms square_round
#print axioms steps_three
end
end FactorPoset.Filter
