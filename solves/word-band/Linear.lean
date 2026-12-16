import Result
import Remove

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p i j L : ℕ}

theorem marked_seven (hw : 1<w) (hp : p.Prime) (hx : High 1 x)
    (he : x.prod = w*p^3) : |value (w ::ₘ x)| ≤ 7*(w:ℤ)^2 := by
  by_cases h : w ∈ x
  · obtain ⟨r,rfl⟩ := exists_cons_of_mem h
    rw [prod_cons] at he
    apply (repeated_cube_bound hw hp (high_cons.mp hx).2
      (Nat.eq_of_mul_eq_mul_left (by omega) he)).trans
    have h1 : (1:ℤ) < w := by exact_mod_cast hw
    nlinarith
  have z := error_exact hw hx h he hp
  change |value (w ::ₘ x)| - _ = _ at z
  have lt : (x.countPerms:ℤ) < 7*(w:ℤ)^2 := by exact_mod_cast remove_three hx hw hp he
  split at z <;> omega

/-- Any multiple of the mark suffices. The estimate does not depend on the prime. -/
theorem multiple (hw : 1<w) (hp : p.Prime) (ht : High 1 t)
    (he : t.prod = w^2*p^3) (hm : ∃ a ∈ t, w ∣ a) :
    value t = prediction w p t ∧ |value t| ≤ 7*(w:ℤ)^2 ∧ 7*(w:ℤ)^2 < (t.prod:ℤ) := by
  have lt : 7*(w:ℤ)^2 < (t.prod:ℤ) := by
    rw [he,mul_comm (w^2)]
    have g : 7 < p^3 := lt_of_lt_of_le (by decide : 7 < 2^3) (Nat.pow_le_pow_left hp.one_lt 3)
    exact_mod_cast Nat.mul_lt_mul_of_pos_right g (pow_pos (show 0<w by omega) 2)
  suffices ans : value t = prediction w p t ∧ |value t| ≤ 7*(w:ℤ)^2 from
    ⟨ans.1,ans.2,lt⟩
  by_cases h : w ∈ t
  · obtain ⟨r,rfl⟩ := exists_cons_of_mem h
    rw [prod_cons,sq,mul_assoc] at he
    have eq := Nat.eq_of_mul_eq_mul_left (show 0<w by omega) he
    exact ⟨present hw hp (high_cons.mp ht).2 eq,marked_seven hw hp (high_cons.mp ht).2 eq⟩
  obtain ⟨b,hb,a,rfl⟩ := hm
  obtain ⟨r,rfl⟩ := exists_cons_of_mem hb
  have ha : 1<a := by
    by_contra! g
    interval_cases a
    · have := (high_cons.mp ht).1;simp at this
    · simp at h
  rw [prod_cons,sq,mul_assoc,mul_assoc] at he
  have er : (a ::ₘ r).prod = w*p^3 := by
    rw [prod_cons]
    exact Nat.eq_of_mul_eq_mul_left (by omega) he
  have hr := (high_cons.mp ht).2
  have no : ¬Extra w p (w*a ::ₘ r) := fun e => h e.1
  have eq := absorbed hw ha hr hp er
  rw [prediction,if_neg no,add_zero,←expected]
  refine ⟨eq,?_⟩
  rw [absorbed hw ha hr hp er,expected,abs_mul,abs_pow,abs_neg,abs_one,one_pow,
    one_mul,Nat.abs_cast]
  have g := Nat.div_le_div_right (c:=card r+1) (insertion (w*a) r)
  rw [Nat.mul_div_cancel_left _ (by omega)] at g
  rw [average,card_cons]
  exact_mod_cast (g.trans (deletion a r)).trans (remove_three (high_cons.mpr ⟨ha,hr⟩) hw hp er).le
theorem list_multiple {k : State} (hk : k.Pairwise (· ≤ ·)) (h : ∀ a ∈ k, 1<a)
    (hw : 1<w) (hp : p.Prime) (he : k.prod = w^2*p^3) (hm : ∃ a ∈ k, w ∣ a) :
    mobiusTop k = (-1:ℤ)^(k.length-1) *
      ((((k:Bag).countPerms / k.length : ℕ):ℤ) + if Extra w p k then 1 else 0) ∧
    |mobiusTop k| ≤ 7*(w:ℤ)^2 ∧ 7*(w:ℤ)^2 < (k.prod:ℤ) := by
  have ans := multiple (t:=(k:Bag)) hw hp (fun a ha => h a (mem_coe.mp ha))
    (by rw [Multiset.prod_coe,he]) (by simpa only [mem_coe] using hm)
  have ck : card (k:Bag) = k.length := by simpa only [line_coe hk] using (len_line (k:Bag)).symm
  rw [value,line_coe hk,prediction,average,ck,Multiset.prod_coe] at ans
  exact ans

#print axioms multiple
#print axioms list_multiple
end
end FactorPoset.Filter
