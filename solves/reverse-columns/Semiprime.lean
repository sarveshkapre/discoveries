import CoreSize
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}

namespace Slots
variable {p q : ℕ} {S D E P : Finset ℕ}

lemma product_pair (hw : w.Prime) (hp : p.Prime) (ha : 1<a) (hb : 1<b) (e : a*b = w*p) :
    a=w ∧ b=p ∨ a=p ∧ b=w := by
  have dv : w ∣ a*b := by rw [e];simp
  rcases hw.dvd_mul.mp dv with h|h
  · obtain ⟨i,rfl⟩ := h
    rw [mul_assoc] at e
    have v := Nat.eq_of_mul_eq_mul_left hw.pos e
    have be := (hp.eq_one_or_self_of_dvd b (by rw [←v];simp)).resolve_left (by omega)
    subst b
    exact .inl ⟨Nat.eq_of_mul_eq_mul_right hp.pos (by rw [mul_assoc,v]),rfl⟩
  · obtain ⟨i,rfl⟩ := h
    rw [mul_left_comm] at e
    have v := Nat.eq_of_mul_eq_mul_left hw.pos e
    have ae := (hp.eq_one_or_self_of_dvd a (by rw [←v];simp)).resolve_left (by omega)
    subst a
    exact .inr ⟨rfl,Nat.eq_of_mul_eq_mul_left hp.pos (by rw [mul_left_comm,v,mul_comm])⟩

lemma prime_rigid (hx : High 1 x) (h : up x t) (pt : ∀ d ∈ t, Nat.Prime d) : x = t := by
  cases h with
  | refl => rfl
  | tail e h =>
    obtain ⟨a,b,r,rfl,rfl⟩ := h
    have m := high_mono hx e
    simp only [high_cons] at m
    have lt := grow m.1 m.2.1
    have g := (pt (a*b) (by simp)).eq_one_or_self_of_dvd a (dvd_mul_right _ _)
    omega

lemma forced_split (hw : w.Prime) (hp : p.Prime) (hx : High 1 x) (miss : w*p ∉ x)
    (h : up x (w*p ::ₘ r)) : up x (w ::ₘ p ::ₘ r) := by
  obtain ⟨u,v,rfl,hu,hv⟩ := isolate h
  rw [high_add] at hx
  have eq : u = w ::ₘ p ::ₘ 0 := by
    cases hu with
    | refl => exact (miss (by simp)).elim
    | tail e h =>
      obtain ⟨a,b,s,rfl,g⟩ := h
      have hi := high_mono hx.1 e
      simp only [high_cons] at hi
      have sz := congrArg Multiset.card g
      simp at sz
      subst s
      have he := congrArg Multiset.prod g
      simp at he
      rcases product_pair hw hp hi.1 hi.2.1 he.symm with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact prime_rigid hx.1 e (by simp [hw,hp])
      rw [cons_swap]
      exact prime_rigid hx.1 e (by simp [hw,hp])
  rw [eq,cons_add,cons_add,zero_add]
  exact stay (stay hv p) w

lemma goes_into (h : up x t) (m : a ∈ x) :
    ∃ b ∈ t, a ∣ b := by
  obtain ⟨s,rfl⟩ := exists_cons_of_mem m
  rcases peel h with ⟨u,_,rfl⟩ | ⟨c,u,_,rfl⟩
  · exact ⟨a,by simp,dvd_refl _⟩
  exact ⟨a*c,by simp,dvd_mul_right _ _⟩

#print axioms forced_split
end Slots

end
end FactorPoset.Filter
