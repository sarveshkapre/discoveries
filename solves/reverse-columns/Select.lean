import BooleanRow
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}

namespace Slots
variable {p q : ℕ} {S D E P : Finset ℕ}

variable {k : ℕ}

lemma joined (w S r) : pile w S ∅ r = S.val.map (w*·) + r := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S m ih =>
    rw [pile_no m (Finset.notMem_empty _),ih,Finset.insert_val_of_notMem m,map_cons,cons_add]

lemma spread (sub : S ⊆ D) (w r) :
    pile w S D r = replicate S.card w + S.val + r := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S m ih =>
    have b : S ⊆ D := fun i hi => sub (by simp [hi])
    rw [pile_yes m (sub (by simp)),ih b,Finset.card_insert_of_notMem m,replicate_succ,
      Finset.insert_val_of_notMem m,cons_add,add_cons,cons_add,cons_add]

lemma partition (sub : S ⊆ P) : S.val + (P \ S).val = P.val := by
  rw [Finset.sdiff_val]
  exact add_tsub_cancel_of_le (le_iff_subset S.nodup |>.mpr sub)

def input (w k : ℕ) (P : Finset ℕ) : Bag := replicate (k-1) w + (P.val + P.val)
def result (w : ℕ) (P S : Finset ℕ) : Bag := S.val.map (w*·) + ((P \ S).val + P.val)

lemma before (pos : 0 < k) (sub : S ⊆ P) (sz : S.card = k) :
    w ::ₘ input w k P = pile w S S ((P \ S).val + P.val) := by
  rw [spread (Finset.Subset.refl _),add_assoc,←add_assoc S.val,partition sub,sz,input,←cons_add,
      ←replicate_succ,Nat.sub_add_cancel pos]

lemma in_high (hw : w.Prime) (hp : Suitable w P) (k : ℕ) : High 1 (input w k P) :=
  high_add.mpr ⟨high_rep hw.one_lt _,by intro i m;rcases mem_add.mp m with h|h <;> exact (hp _ h).1.one_lt⟩

lemma in_max (hp : Suitable w P) (m : a ∈ input w k P) : a ≤ w := by
  rcases mem_add.mp m with v|v
  · exact (mem_replicate.mp v).2.le
  rcases mem_add.mp v with h|h <;> exact (hp _ h).2.le

lemma marked_sign (hw : w.Prime) (hp : Suitable w P) (sub : S ⊆ P)
    (sz : S.card = k) (pos : 0<k) :
    Krow w (result w P S) (input w k P) = -(-1:ℤ)^k := by
  have hs : Suitable w S := fun p m => hp p (sub m)
  have hr : Below w ((P \ S).val + P.val) := by
    intro a m
    rcases mem_add.mp m with h|h
    · exact (hp a (Finset.mem_sdiff.mp h).1).2
    exact (hp a h).2
  have rh : High 1 ((P \ S).val + P.val) := by
    intro a m
    rcases mem_add.mp m with h|h
    · exact (hp a (Finset.mem_sdiff.mp h).1).1.one_lt
    exact (hp a h).1.one_lt
  rw [result,←joined,row_formula hw hs hr rh (in_high hw hp k),formula,
    Finset.sum_eq_single_of_mem S (Finset.mem_powerset.mpr (Finset.Subset.refl _))]
  · have ne : S ≠ ∅ := by intro e;rw [e,Finset.card_empty] at sz;omega
    rw [point,before pos sub sz,if_pos rfl,sign,if_neg ne,sz,zero_sub,mul_one]
  intro D md ne
  have ds := Finset.mem_powerset.mp md
  obtain ⟨p,m,n⟩ := Finset.not_subset.mp (show ¬S ⊆ D from fun h => ne (Finset.Subset.antisymm ds h))
  have large : w*p ∈ pile w S D ((P \ S).val + P.val) := by
    unfold pile
    exact mem_add.mpr (.inl (mem_sum.mpr ⟨p,m,by simp [n]⟩))
  have small : w*p ∉ w ::ₘ input w k P := by
    have l := grow hw.one_lt (hs p m).1.one_lt
    exact fun mm => l.not_ge (in_max hp ((mem_cons.mp mm).resolve_left l.ne'))
  rw [point,if_neg (by intro e;rw [←e] at large;contradiction),mul_zero]

lemma detectable (hw : w.Prime) (hp : Suitable w P) (S : Finset ℕ)
    (m : p ∈ P) : w*p ∈ result w P S ↔ p ∈ S := by
  have l := grow hw.one_lt (hp p m).1.one_lt
  constructor
  · intro h
    rcases mem_add.mp h with u|u
    · obtain ⟨q,n,e⟩ := mem_map.mp u
      exact (Nat.eq_of_mul_eq_mul_left hw.pos e) ▸ n
    rcases mem_add.mp u with h|h
    · exact (l.not_ge (hp _ (Finset.mem_sdiff.mp h).1).2.le).elim
    exact (l.not_ge (hp _ h).2.le).elim
  exact fun h => mem_add.mpr (.inl (mem_map.mpr ⟨p,h,rfl⟩))

theorem distinct (hw : w.Prime) (hp : Suitable w P) (k : ℕ) :
    Set.InjOn (result w P) (↑(Finset.powersetCard k P)) := by
  intro S ms D md e
  have ss := (Finset.mem_powersetCard.mp ms).1
  have sd := (Finset.mem_powersetCard.mp md).1
  ext p
  by_cases m : p ∈ P
  · rw [←detectable hw hp S m,←detectable hw hp D m,e]
  exact iff_of_false (fun h => m (ss h)) (fun h => m (sd h))

#print axioms marked_sign
#print axioms distinct
end Slots

end
end FactorPoset.Filter
