import Numbers
import Strict

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p i j L : ℕ}

theorem cube_factor (hp : p.Prime) (hx : High 1 x) (he : x.prod = p^3) :
    x = p^3 ::ₘ 0 ∨ x = p ::ₘ p^2 ::ₘ 0 ∨ x = p ::ₘ p ::ₘ p ::ₘ 0 := by
  induction x using Multiset.induction_on with
  | empty => have := one_lt_pow₀ hp.one_lt (by decide : 3≠0);simp at he;omega
  | cons a r _ =>
    rw [high_cons] at hx
    rw [prod_cons] at he
    obtain ⟨i,hi,e⟩ := (Nat.dvd_prime_pow hp).mp (show a ∣ p^3 from ⟨_,he.symm⟩)
    interval_cases i
    · simp at e;omega
    · rw [pow_one] at e;subst a
      rw [pow_succ' p 2] at he
      rcases square_factor hp hx.2 (Nat.eq_of_mul_eq_mul_left hp.pos he) with h|h
      · exact .inr (.inl (by rw [h]))
      · exact .inr (.inr (by rw [h]))
    · subst a
      rw [pow_succ p 2] at he
      rw [sole_prime hp hx.2 (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) he),cons_swap]
      exact .inr (.inl rfl)
    · subst a
      rw [one_factor hx.2 (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 3) (by simpa using he))]
      exact .inl rfl

theorem repeated_cube_bound (hw : 1<w) (hp : p.Prime) (hr : High 1 r)
    (he : r.prod = p^3) : |value (w ::ₘ w ::ₘ r)| ≤ 3 := by
  rcases table_cases hw hp with ⟨_,A,B,C⟩|⟨_,A,B,C⟩|⟨_,A,B,C⟩|⟨_,A,B,C⟩ <;>
    rcases cube_factor hp hr he with rfl|rfl|rfl <;> (first | rw [A] | rw [B] | rw [C]) <;> norm_num

theorem cube_bound (hw : 1<w) (hp : p.Prime) (hx : High 1 x)
    (he : x.prod = w*p^3) : |value (w ::ₘ x)| ≤ (x.prod:ℤ)^2 := by
  by_cases h : w ∈ x
  · obtain ⟨r,rfl⟩ := exists_cons_of_mem h
    have he' := he
    rw [prod_cons] at he'
    apply (repeated_cube_bound hw hp (high_cons.mp hx).2
      (Nat.eq_of_mul_eq_mul_left (by omega) he')).trans
    have lt := hw.trans (grow hw (one_lt_pow₀ hp.one_lt (by decide : 3 ≠ 0)))
    have g : (2:ℤ) ≤ ↑((w ::ₘ r).prod) := by rw [he];exact_mod_cast lt
    nlinarith
  have z := error_exact hw hx h he hp
  change |value (w ::ₘ x)| - _ = _ at z
  have lt : (x.countPerms : ℤ) < (x.prod : ℤ)^2 := by
    exact_mod_cast strict_perms hx (cube_nonempty hw hp he)
  split at z <;> omega

#print axioms cube_factor
#print axioms repeated_cube_bound
#print axioms cube_bound
end
end FactorPoset.Filter
