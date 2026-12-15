import Attach

namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d : ℕ}
variable {p i j L : ℕ}

lemma cube_nonempty (hw : 1<w) (hp : p.Prime) (he : x.prod = w*p^3) : 0<card x := by
  apply card_pos.mpr
  intro h
  have e := hw.trans (grow hw (one_lt_pow₀ hp.one_lt (by decide : 3≠0)))
  rw [h,prod_zero] at he
  omega

theorem cube_cancel {g : Bag → ℤ} (hw : 1<w) (hx : High 1 x) (h : w ∉ x)
    (he : x.prod = w*p^3) (hp : p.Prime) (hg : Resolves p 1 x g) :
    value (w ::ₘ x) = (-1:ℤ)^card x * (x.countPerms:ℤ) - g x := by
  have hn := cube_nonempty hw hp he
  have term : ∀ a ∈ x.toFinset, value (plug w x a) =
      (-1:ℤ)^(card x-1)*((x.erase a).countPerms:ℤ) -
        (if a=p then point (repeatedPair p w) x else 0) := by
    intro a ha
    obtain ⟨r,rfl⟩ := exists_cons_of_mem (mem_toFinset.mp ha)
    rw [plug,erase_cons_head,card_cons,Nat.add_sub_cancel]
    exact cube_term hw (high_cons.mp hx).1 (high_cons.mp hx).2 hp he
  have cnt : (∑ a ∈ x.toFinset, if a=p then point (repeatedPair p w) x else 0) =
      point (repeatedPair p w) x := by
    rw [Finset.sum_ite_eq']
    split
    · rfl
    · rename_i no
      have ne : x ≠ repeatedPair p w := fun e => no (by simp [e,repeatedPair])
      rw [point,if_neg ne]
  have row := cube_rows hw hx hn h he hp hg
  rw [Finset.sum_congr rfl term,Finset.sum_sub_distrib,cnt,←Finset.mul_sum,
    ←Nat.cast_sum,count_heads hn] at row
  rw [show card x = (card x - 1)+1 by omega,pow_succ]
  linear_combination row

#print axioms cube_cancel
end
end FactorPoset.Filter
