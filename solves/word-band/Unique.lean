import SumRule
import Transfer

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}

/-- The squarefree residual permits unboundedly many different prime factors. -/
theorem unique_value (hw : 1 < w) (hx : High 1 x) (h : w ∉ x)
    (he : x.prod = w*d) (hd : Squarefree d) :
    value (w ::ₘ x) = (-1:ℤ)^card x * (x.countPerms:ℤ) := by
  by_cases hc : Covered w d
  · by_cases h0 : x = 0
    · subst x
      rw [singleton_value]; simp
    have hn := card_pos.mpr h0
    have term : ∀ a ∈ x.toFinset, value (plug w x a) =
        (-1:ℤ)^(card x - 1) * ((x.erase a).countPerms:ℤ) := by
      intro a ha
      obtain ⟨y,rfl⟩ := exists_cons_of_mem (mem_toFinset.mp ha)
      rw [high_cons] at hx
      rw [plug,erase_cons_head,card_cons,Nat.add_sub_cancel]
      exact guarded_value (hw.trans (grow hw hx.1)) hx.2 (.inl (enlarged hw hx.1 he hd))
    rw [rule hw hx h hn he hd hc,Finset.sum_congr rfl term,← Finset.mul_sum,← Nat.cast_sum,
      count_heads hn]
    conv_rhs => rw [show card x = (card x - 1)+1 by omega, pow_succ]
    ring
  · exact uncovered hw hx h he hd hc

theorem unique_bound (hw : 1 < w) (hx : High 1 x) (h : w ∉ x)
    (he : x.prod = w*d) (hd : Squarefree d) :
    |mobiusTop (line (w ::ₘ x))| ≤ (x.prod:ℤ)^2 := by
  change |value (w ::ₘ x)| ≤ _
  rw [unique_value hw hx h he hd,abs_mul,abs_pow]
  simpa using (show (x.countPerms:ℤ) ≤ (x.prod:ℤ)^2 by exact_mod_cast perms_sq hx)

#print axioms unique_value
#print axioms unique_bound
end
end FactorPoset.Filter
