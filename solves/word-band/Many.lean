import Remove
import Cost
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p q i j L : ℕ}


open FactorPoset.Bounds

lemma asc_pos (t k : ℕ) : 1 ≤ (t+1).ascFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.ascFactorial_succ]
    exact Nat.mul_pos (by omega) ih

theorem strip_primes (hw : 1<w) (hx : High 1 x) (hs : ∀ a ∈ s, Nat.Prime a)
    (e : d*x.prod = w*s.prod) :
    ∃ y : Bag, High 1 y ∧ y.prod ≤ w ∧ card x ≤ card y + card s ∧
      x.countPerms ≤ (card y+1).ascFactorial (card s) * y.countPerms := by
  induction s using Multiset.induction_on generalizing x d with
  | empty =>
    rw [prod_zero,mul_one] at e
    have le := Nat.le_of_dvd (show 0<w by omega) (show x.prod ∣ w from ⟨d,by rw [←e,mul_comm]⟩)
    exact ⟨x,hx,le,by simp,by simp⟩
  | cons p s ih =>
    by_cases h : x=0
    · subst x
      exact ⟨0,hx,by simp;omega,by simp,by simpa using asc_pos 0 (card (p ::ₘ s))⟩
    have e' : d*x.prod = w*s.prod*p^(0+1) := by rw [e,prod_cons];ring
    obtain ⟨a,c,r,rfl,er⟩ := extract_entry (hs p (mem_cons_self ..)) (card_pos.mpr h) e'
    rw [pow_zero,mul_one] at er
    obtain ⟨y,hy,le,size,g⟩ := ih (high_cons.mp hx).2 (fun v m => hs _ (mem_cons_of_mem m)) er
    refine ⟨y,hy,le,by rw [card_cons,card_cons];omega,(insertion a r).trans ?_⟩
    rw [card_cons,Nat.ascFactorial_succ,mul_assoc]
    exact Nat.mul_le_mul (by omega) g

lemma product_min (k : ℕ) : (k+1).factorial ≤ floorProd k := by
  induction k with
  | zero => simp [floorProd]
  | succ k ih =>
    have u : k+2 ≤ threshold k := by
      by_cases h : k < 11
      · interval_cases k <;> decide
      rw [threshold,if_neg h];omega
    rw [Nat.factorial_succ, floorProd,Finset.prod_range_succ,mul_comm]
    exact Nat.mul_le_mul ih u

#print axioms strip_primes
end
end FactorPoset.Filter
