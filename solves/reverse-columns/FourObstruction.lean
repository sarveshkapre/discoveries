import ManyPrimes
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}

namespace Slots
variable {p q : ℕ} {S D E P : Finset ℕ}

open FactorPoset.Filter.Tree
variable {k N : ℕ}


def expense (w : ℕ) (x : Bag) := ∑ t ∈ layer w 4 x, ticket w x t

lemma square_input (w : ℕ) (P : Finset ℕ) :
    (w ::ₘ input w 4 P).prod = (w^2 * P.val.prod)^2 := by
  rw [input,prod_cons,prod_add,prod_replicate,prod_add]
  norm_num
  ring

theorem square_family {m : ℕ} (hm : 6 ≤ m) (hw : w.Prime) (big : 2^(5*m) < w) :
    (2:ℝ)^m / 31104 ≤ expense w (input w 4 (Nat.primesLE (2^(5*m)))) := by
  have hp : Suitable w (Nat.primesLE (2^(5*m))) := fun p u =>
    ⟨(Nat.mem_primesLE.mp u).2,lt_of_le_of_lt (Nat.mem_primesLE.mp u).1 big⟩
  have b := lower hw hp (show 4≤4 from le_rfl)
    (fun p u => (Nat.mem_primesLE.mp u).1) (by exact Nat.one_le_pow _ _ (by decide))
  rw [Nat.primesLE_card_eq_primeCounting] at b
  exact (four hm).trans b

theorem unbounded (C : ℝ) :
    ∃ (w : ℕ) (x : Bag), w.Prime ∧ High 1 x ∧ 0 < card x ∧ (∀ a ∈ x, a ≤ w) ∧
      (∃ u : ℕ, (w ::ₘ x).prod = u^2) ∧ C < expense w x := by
  obtain ⟨n,h⟩ := pow_unbounded_of_one_lt (C*31104) (by norm_num : (1:ℝ)<2)
  let m := max n 6
  have hm : 6 ≤ m := le_max_right _ _
  obtain ⟨w,b,hw⟩ := Nat.exists_infinite_primes (2^(5*m)+1)
  have big : 2^(5*m) < w := b
  let P := Nat.primesLE (2^(5*m))
  have hp : Suitable w P := fun p u =>
    ⟨(Nat.mem_primesLE.mp u).2,lt_of_le_of_lt (Nat.mem_primesLE.mp u).1 big⟩
  have z : C < (2:ℝ)^m / 31104 := by
    rw [lt_div_iff₀ (by norm_num : (0:ℝ)<31104)]
    exact h.trans_le (pow_le_pow_right₀ (by norm_num) (le_max_left n 6))
  exact ⟨w,input w 4 P,hw,in_high hw hp 4,by simp [input],
    fun _ a => in_max hp a,⟨_,square_input w P⟩,z.trans_le (square_family hm hw big)⟩

lemma sub_tail (hw : 1 < w) (hx : High 1 x) :
    expense w x ≤ ∑ t ∈ tailTerms w x, ticket w x t := by
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ h _ => nonnegative hw hx h)

theorem refute : ¬ TailBound := by
  intro h
  obtain ⟨w,x,hw,hx,n,u,_,e⟩ := unbounded (3/8)
  exact e.not_ge ((sub_tail hw.one_lt hx).trans (h w x hw.one_lt hx n u))

#print axioms square_family
#print axioms unbounded
#print axioms refute
end Slots

end
end FactorPoset.Filter
