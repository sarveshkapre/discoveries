import LabelMap

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p q i j L : ℕ}


open CubeEncoding

lemma four_dependent (hw : 1<w) (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (dv : w ∣ p^2*q) : Four w p q := by
  obtain ⟨u,v,hu,hv,rfl⟩ := Nat.dvd_mul.mp dv
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp hu
  obtain ⟨j,hj,rfl⟩ := (Nat.dvd_prime_pow hq).mp (show v ∣ q^1 by simpa using hv)
  have h : 1<2^i*3^j ∧ Four (2^i*3^j) 2 3 := by
    interval_cases i <;> interval_cases j
    · simp at hw
    · exact ⟨by decide,four_3_2⟩
    · exact ⟨by decide,four_2_2⟩
    · exact ⟨by decide,four_6_2⟩
    · exact ⟨by decide,four_4_2⟩
    · exact ⟨by decide,four_12_2⟩
  have hin : Set.InjOn (code p q) {a | a ∣ (2^i*3^j)^2*(2^2*3)} := by
    have e : (2^i*3^j)^2*(2^2*3) = 2^(i*2+2)*3^(j*2+1) := by
      rw [pow_add,pow_add, pow_mul, pow_mul,pow_one];ring
    rw [e]
    exact code_faithful hp.one_lt hq.one_lt (fun d => miss_p hq hp ne.symm (hp.dvd_of_dvd_pow d))
  have A : code p q 2 = p := by simpa using code_eq p q 1 0
  have B : code p q 3 = q := by simpa using code_eq p q 0 1
  have f := four_map (code_mul p q) hin h.1 (by decide) (by decide) h.2
  rwa [code_eq,A,B] at f

theorem four_all (hw : 1<w) (hp : p.Prime) (hq : q.Prime) (ne : p≠q) :
    Four w p q := by
  by_cases dv : w ∣ p^2*q
  · exact four_dependent hw hp hq ne dv
  have h := four_map (tag_mul w p q) (independent_tag hw hp hq ne dv)
    (by decide) (by decide) (by decide) four_5_2
  rwa [tag_5,tag_2,tag_3] at h

theorem two_all (hw : 1<w) (hp : p.Prime) : Two w p := by
  by_cases dv : w ∣ p^2
  · obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow hp).mp dv
    have h : 1<2^i ∧ Two (2^i) 2 := by
      interval_cases i
      · simp at hw
      · exact ⟨by decide,two_2_2⟩
      · exact ⟨by decide,two_4_2⟩
    have hin : Set.InjOn (code p 1) {a | a ∣ (2^i)^2*2^2} := by
      rw [←pow_mul,←pow_add];exact pure hp.one_lt
    have f := two_map (code_mul p 1) hin h.1 (by decide) h.2
    have A : code p 1 (2^i) = p^i := by simpa using code_eq p 1 i 0
    have B : code p 1 2 = p := by simpa using code_eq p 1 1 0
    rwa [A,B] at f
  have h := two_map (code_mul w p) (code_faithful (m:=2) hw hp.one_lt dv) (by decide) (by decide) two_2_3
  have A : code w p 2 = w := by simpa using code_eq w p 1 0
  have B : code w p 3 = p := by simpa using code_eq w p 0 1
  rwa [A,B] at h

lemma p2q_cases (hp : p.Prime) (hq : q.Prime) (hr : High 1 r) (he : r.prod = p^2*q) :
    r = p^2*q ::ₘ 0 ∨ r = p ::ₘ p*q ::ₘ 0 ∨ r = q ::ₘ p^2 ::ₘ 0 ∨
    r = p ::ₘ p ::ₘ q ::ₘ 0 := by
  obtain ⟨a,s,rfl,⟨b,rfl⟩⟩ := contains_prime hq (show q ∣ r.prod by rw [he];exact dvd_mul_left ..)
  rw [prod_cons,mul_assoc,mul_comm (p^2)] at he
  have eq := Nat.eq_of_mul_eq_mul_left hq.pos he
  have hs := (high_cons.mp hr).2
  by_cases eb : b=1
  · subst b
    rw [one_mul] at eq
    rw [mul_one]
    rcases square_factor hp hs eq with e|e
    · exact .inr (.inr (.inl (by rw [e])))
    · exact .inr (.inr (.inr (by rw [e,cons_swap q p,cons_swap q p 0])))
  have bd : b ∣ p^2 := ⟨_,eq.symm⟩
  have pos := Nat.pos_of_dvd_of_pos bd (pow_pos hp.pos 2)
  rcases divides_square hp (by omega) bd with eb|eb
  · subst b
    rw [sq] at eq
    right;left
    rw [sole_prime hp hs (Nat.eq_of_mul_eq_mul_left hp.pos eq),mul_comm q p,cons_swap]
  · subst b
    left;rw [one_factor hs (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by simpa using eq)),mul_comm]

theorem repeat_cross (hw : 1<w) (hp : p.Prime) (hq : q.Prime) (ne : p≠q)
    (hr : High 1 r) (he : r.prod = p^2*q) : Fits (w ::ₘ w ::ₘ r) := by
  obtain ⟨A,B,C,D⟩ := four_all hw hp hq ne
  rcases p2q_cases hp hq hr he with rfl|rfl|rfl|rfl
  · exact A
  · exact B
  · exact C
  · exact D

#print axioms two_all
#print axioms repeat_cross
end
end FactorPoset.Filter
