import Shallow
import Linear
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p q i j L : ℕ}


lemma pair_primes (hp : p.Prime) (hq : q.Prime) (ne : p≠q) : Squarefree (p*q) :=
  (Nat.squarefree_mul (hp.coprime_iff_not_dvd.mpr (miss_p hq hp ne.symm))).mpr
    ⟨hp.squarefree,hq.squarefree⟩

lemma product_class {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) :
    Squarefree (a*b*c) ∨ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ a*b*c = p^2*q := by
  by_cases ab : a=b
  · subst b; exact .inr ⟨a,c,ha,hc,by rw [sq]⟩
  by_cases ac : a=c
  · subst c; exact .inr ⟨a,b,ha,hb,by ring⟩
  by_cases bc : b=c
  · subst c; exact .inr ⟨b,a,hb,ha,by ring⟩
  have g : Nat.Coprime (a*b) c := by
    apply Nat.Coprime.symm
    exact hc.coprime_iff_not_dvd.mpr fun h =>
      (hc.dvd_mul.mp h).elim (miss_p ha hc ac) (miss_p hb hc bc)
  exact .inl ((Nat.squarefree_mul g).mpr ⟨pair_primes ha hb ab,hc.squarefree⟩)

theorem residual_cases (hd : 0<d) (h : Squarefree d ∨ d.primeFactorsList.length ≤ 3) :
    Squarefree d ∨ (∃ p : ℕ, p.Prime ∧ d=p^2) ∨ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ d=p^2*q) := by
  rcases h with h|h
  · exact .inl h
  have e := Nat.prod_primeFactorsList hd.ne'
  have g : ∀ a ∈ d.primeFactorsList, Nat.Prime a := fun _ m => Nat.prime_of_mem_primeFactorsList m
  generalize d.primeFactorsList = l at h g e
  subst d
  match l with
  | [] => exact .inl squarefree_one
  | [a] => left;simpa using (g a (by simp)).squarefree
  | [a,b] =>
    have ha := g a (by simp)
    have hb := g b (by simp)
    simp only [List.prod_cons,List.prod_nil,mul_one]
    by_cases ne : a=b
    · exact .inr (.inl ⟨a,ha,by rw [ne,sq]⟩)
    exact .inl (pair_primes ha hb ne)
  | [a,b,c] =>
    simp only [List.prod_cons,List.prod_nil,mul_one,←mul_assoc]
    rcases product_class (g a (by simp)) (g b (by simp)) (g c (by simp)) with hh|hh
    · exact .inl hh
    exact .inr (.inr hh)
  | _::_::_::_::_ => simp at h;omega

theorem two_linear (hw : 1<w) (hp : p.Prime) (ht : High 1 t)
    (he : t.prod = w^2*p^2) (hm : ∃ a ∈ t, w ∣ a) :
    value t = answer t (ConstantPair t) ∧ |value t| < (t.prod:ℤ) := by
  have f := square_round hw hp ht he hm
  obtain ⟨x,hx,ex,g⟩ := peel_average hw ht he hm
  have l := steps_two hx hw hp ex
  have l' : average t + 1 < w^2*p^2 := by
    have u := Nat.mul_le_mul_left (w^2) (Nat.pow_le_pow_left hp.one_lt 2)
    have v : 4 ≤ w^2 := Nat.pow_le_pow_left hw 2
    nlinarith
  refine ⟨f,?_⟩
  rw [abs_answer f,he]
  have u : (average t : ℤ)+1 < ((w^2*p^2:ℕ):ℤ) := by exact_mod_cast l'
  split <;> omega

theorem three_linear (hw : 1<w) (hp : p.Prime) (hq : q.Prime) (ht : High 1 t)
    (he : t.prod = w^2*(p^2*q)) (hm : ∃ a ∈ t, w ∣ a) :
    value t = answer t (if p=q then Extra w p t else Special w p q t) ∧
    |value t| ≤ 7*(w:ℤ)^2 ∧ 7*(w:ℤ)^2 < (t.prod:ℤ) := by
  by_cases e : p=q
  · subst q
    rw [if_pos rfl]
    rw [←pow_succ] at he
    exact multiple hw hp ht he hm
  rw [if_neg e]
  have f := mixed_value hw hp hq e ht he hm
  obtain ⟨x,hx,ex,g⟩ := peel_average hw ht he hm
  have l := g.trans_lt (steps_three hx hw hp hq ex)
  have u : (average t:ℤ) < 7*(w:ℤ)^2 := by exact_mod_cast l
  refine ⟨f,?_,?_⟩
  · rw [abs_answer f]
    split <;> omega
  · rw [he,mul_comm (w^2)]
    have v : 7 < p^2*q := lt_of_lt_of_le (by decide : 7 < 2^2*2)
      (Nat.mul_le_mul (Nat.pow_le_pow_left hp.one_lt 2) hq.one_lt)
    exact_mod_cast Nat.mul_lt_mul_of_pos_right v (pow_pos (show 0<w by omega) 2)

#print axioms residual_cases
#print axioms two_linear
#print axioms three_linear
end
end FactorPoset.Filter
