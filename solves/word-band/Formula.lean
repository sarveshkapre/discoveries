import Orders
import Projection

namespace FactorPoset.Filter
open Multiset
variable {x : Bag} {w : ℕ}

/-- A marked factor can be indistinguishable from a product of other entries.
Two indispensable entries suffice to recover the signed multinomial. -/
theorem guarded_value (hw : 1<w) (hx : High 1 x) (g : Good w x) :
    value (w ::ₘ x) = (-1:ℤ)^card x * (x.countPerms:ℤ) := by
  induction x using (measure Multiset.card).wf.induction generalizing w with
  | h x ih =>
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
      exact ih y (by change card y < card (a ::ₘ y); simp)
        (hw.trans (grow hw hx.1)) hx.2 (good_after g)
    rw [consume hw hx hn g,Finset.sum_congr rfl term,← Finset.mul_sum,← Nat.cast_sum,
      count_heads hn]
    conv_rhs => rw [show card x = (card x - 1)+1 by omega, pow_succ]
    ring

theorem guarded_list {l : State} (hl : l.Pairwise (· ≤ ·)) (hw : 1<w) (hx : High 1 x)
    (he : (↑l : Bag) = w ::ₘ x) (g : Good w x) :
    mobiusTop l = (-1:ℤ)^card x * (x.countPerms:ℤ) := by
  rw [← guarded_value hw hx g,←he,value,line_coe hl]

#print axioms guarded_value
#print axioms guarded_list
end FactorPoset.Filter
