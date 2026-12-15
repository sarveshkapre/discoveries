import PrimeSquare
import DoubleRule

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}

variable {p : ℕ}

lemma once_attached (hw : 1 < w) (ha : 1 < a) (hr : High 1 r) (hp : p.Prime)
    (he : (a ::ₘ r).prod = w*p^2) :
    value (w*a ::ₘ r) = (-1:ℤ)^card r * (r.countPerms:ℤ) := by
  have hw' := hw.trans (grow hw ha)
  by_cases h : w*a ∣ r.prod
  · obtain ⟨k,hk⟩ := h
    have div : a*a ∣ p^2 := by
      refine ⟨k,?_⟩
      apply Nat.eq_of_mul_eq_mul_left (show 0 < w by omega)
      rw [←he,prod_cons,hk]
      ring
    have aa : a = p := by
      have dt := (dvd_mul_right _ _).trans div
      rcases divides_square hp ha dt with h|h
      · exact h
      have le := Nat.le_of_dvd (pow_pos hp.pos 2) div
      have := grow ha ha
      omega
    rw [prod_cons,aa,sq,mul_left_comm] at he
    have ep : r.prod = w*a := by rw [aa];exact Nat.eq_of_mul_eq_mul_left hp.pos he
    by_cases mem : w*a ∈ r
    · obtain ⟨s,rfl⟩ := exists_cons_of_mem mem
      rw [prod_cons] at ep
      have es := one_factor (high_cons.mp hr).2 (Nat.eq_of_mul_eq_mul_left
        (show 0 < w*a by omega) (by simpa using ep))
      subst s
      rw [pair_value,words_fresh (notMem_zero _)]
      simp
    exact unique_value hw' hr mem (d:=1) (by simpa using ep) squarefree_one
  exact guarded_value hw' hr (.inl h)

theorem square_word (hw : 1 < w) (hx : High 1 x) (h : w ∉ x)
    (he : x.prod = w*p^2) (hp : p.Prime) :
    value (w ::ₘ x) = (-1:ℤ)^card x * (x.countPerms:ℤ) := by
  by_cases h0 : x = 0
  · subst x
    rw [singleton_value]; simp
  have hn := card_pos.mpr h0
  have term : ∀ a ∈ x.toFinset, value (plug w x a) =
      (-1:ℤ)^(card x - 1) * ((x.erase a).countPerms:ℤ) := by
    intro a ha
    obtain ⟨y,rfl⟩ := exists_cons_of_mem (mem_toFinset.mp ha)
    rw [high_cons] at hx
    rw [plug,erase_cons_head,card_cons,Nat.add_sub_cancel]
    exact once_attached hw hx.1 hx.2 hp he
  rw [from_rows hw hx h hn (fun _ => square_fiber hw hx h he hp),
    Finset.sum_congr rfl term,← Finset.mul_sum,← Nat.cast_sum,count_heads hn]
  conv_rhs => rw [show card x = (card x - 1)+1 by omega, pow_succ]
  ring

#print axioms square_word
end
end FactorPoset.Filter
