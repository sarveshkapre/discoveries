import PrimeSquare

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p i j L : ℕ}

lemma into_single (h : x.prod = a) (ha : 1 < a) : up x (a ::ₘ 0) := by
  induction x using (measure Multiset.card).wf.induction with
  | h x ih =>
    induction x using Multiset.induction_on with
    | empty => simp at h; omega
    | cons b y _ =>
      induction y using Multiset.induction_on with
      | empty => simp at h; subst b; exact .refl
      | cons c r _ =>
        exact (join b c r).reach.trans
          (ih (b*c ::ₘ r) (by change card (b*c ::ₘ r) < _;simp)
            ((join b c r).prod_eq.symm.trans h))

lemma sole_prime (hp : p.Prime) (hx : High 1 x) (he : x.prod = p) : x = p ::ₘ 0 := by
  induction x using Multiset.induction_on with
  | empty => simp at he;exact (hp.ne_one he.symm).elim
  | cons a r _ =>
    rw [high_cons] at hx
    rw [prod_cons] at he
    have e := ((Nat.dvd_prime hp).mp (show a ∣ p from ⟨_,he.symm⟩)).resolve_left (ne_of_gt hx.1)
    subst a
    rw [one_factor hx.2 (Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using he))]

lemma prime_head (hp : p.Prime) (hx : High 1 x) :
    up x (p ::ₘ r) ↔ ∃ y, x = p ::ₘ y ∧ up y r := by
  constructor
  · intro hu
    obtain ⟨u,v,rfl,ha,hb⟩ := isolate hu
    have he : u.prod = p := by simpa using up_prod ha
    exact ⟨v,by rw [sole_prime hp (high_add.mp hx).1 he,cons_add,zero_add],hb⟩
  · rintro ⟨y,rfl,h⟩
    exact stay h p

lemma prime_target (hp : p.Prime) (hx : High 1 x) (he : x.prod = p*L)
    (hl : 1 < L) : up x (p ::ₘ L ::ₘ 0) ↔ 1 ≤ count p x := by
  rw [prime_head hp hx]
  constructor
  · rintro ⟨y,rfl,_⟩
    simp
  · intro g
    obtain ⟨y,rfl⟩ := exists_cons_of_mem (count_pos.mp g)
    rw [prod_cons] at he
    exact ⟨y,rfl,into_single (Nat.eq_of_mul_eq_mul_left hp.pos he) hl⟩

lemma square_factor (hp : p.Prime) (hx : High 1 x) (he : x.prod = p^2) :
    x = p^2 ::ₘ 0 ∨ x = p ::ₘ p ::ₘ 0 := by
  induction x using Multiset.induction_on with
  | empty => have := one_lt_pow₀ hp.one_lt (by decide : 2 ≠ 0);simp at he;omega
  | cons a r _ =>
    rw [high_cons] at hx
    rw [prod_cons] at he
    rcases divides_square hp hx.1 (show a ∣ p^2 from ⟨_,he.symm⟩) with e|e
    · subst a;right
      rw [sq] at he
      rw [sole_prime hp hx.2 (Nat.eq_of_mul_eq_mul_left hp.pos he)]
    · subst a;left
      rw [one_factor hx.2 (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) (by simpa using he))]

lemma square_target (hp : p.Prime) (hx : High 1 x) (he : x.prod = p^2*L)
    (hl : 1 < L) :
    up x (p^2 ::ₘ L ::ₘ 0) ↔ p^2 ∈ x ∨ 2 ≤ count p x := by
  constructor
  · intro h
    obtain ⟨u,v,rfl,hg,_⟩ := isolate h
    rcases square_factor hp (high_add.mp hx).1 (by simpa using up_prod hg) with e|e
    · left;rw [e,cons_add];simp
    · right;rw [e,cons_add,cons_add,count_cons_self,count_cons_self];omega
  · rintro (hm|hm)
    · obtain ⟨y,rfl⟩ := exists_cons_of_mem hm
      rw [prod_cons] at he
      exact stay (into_single (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) he) hl) _
    obtain ⟨y,rfl⟩ := exists_cons_of_mem (count_pos.mp (lt_of_lt_of_le (by decide) hm))
    rw [count_cons_self] at hm
    obtain ⟨v,rfl⟩ := exists_cons_of_mem (count_pos.mp (show 0<count p y by omega))
    rw [prod_cons,prod_cons,←mul_assoc,←sq] at he
    rw [sq]
    exact (join p p v).reach.trans
      (stay (into_single (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) he) hl) _)

#print axioms square_target
end
end FactorPoset.Filter
