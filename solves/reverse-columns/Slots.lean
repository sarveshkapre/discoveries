import Semiprime
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section
variable {x y z u v r s t : Bag} {w a b c d i j : ℕ}

namespace Slots
variable {p q : ℕ} {S D E P : Finset ℕ}

def Suitable (w : ℕ) (S : Finset ℕ) := ∀ p ∈ S, Nat.Prime p ∧ p < w
def pile (w : ℕ) (S D : Finset ℕ) (r : Bag) : Bag :=
  (∑ p ∈ S, if p ∈ D then (w ::ₘ p ::ₘ (0:Bag)) else w*p ::ₘ 0) + r

@[simp] lemma pile_empty (w : ℕ) (D : Finset ℕ) (r : Bag) :
    pile w ∅ D r = r := by simp [pile]

lemma pile_yes (m : p ∉ S) (d : p ∈ D) :
    pile w (insert p S) D r = w ::ₘ p ::ₘ pile w S D r := by
  simp [pile,Finset.sum_insert m,d]

lemma pile_no (m : p ∉ S) (d : p ∉ D) :
    pile w (insert p S) D r = w*p ::ₘ pile w S D r := by
  simp [pile,Finset.sum_insert m,d]

lemma move_front (p w : ℕ) (S D : Finset ℕ) (r : Bag) :
    p ::ₘ pile w S D r = pile w S D (p ::ₘ r) := by simp [pile]

lemma pile_mono (S D w r) : up (pile w S D r) (pile w S ∅ r) := by
  induction S using Finset.induction_on with
  | empty => simp;exact .refl
  | @insert p S m ih =>
    rw [pile_no m (Finset.notMem_empty _)]
    by_cases h : p ∈ D
    · rw [pile_yes m h]
      exact (stay (stay ih _) _).tail (join _ _ _)
    rw [pile_no m h]
    exact stay ih _

lemma expand_missing (hw : w.Prime) (hs : Suitable w S) (hx : High 1 x)
    (h : up x (pile w S ∅ r)) (miss : ∀ p ∈ S, p ∈ D → w*p ∉ x) :
    up x (pile w S D r) := by
  induction S using Finset.induction_on generalizing r with
  | empty => simpa using h
  | @insert p S m ih =>
    have hS : Suitable w S := fun q u => hs q (by simp [u])
    have hM : ∀ q ∈ S, q ∈ D → w*q ∉ x := fun q u => miss q (by simp [u])
    rw [pile_no m (Finset.notMem_empty _)] at h
    by_cases d : p ∈ D
    · have v := forced_split hw (hs p (by simp)).1 hx (miss p (by simp) d) h
      rw [pile_yes m d, move_front, move_front]
      rw [move_front,move_front] at v
      exact ih hS v hM
    rw [pile_no m d,move_front]
    rw [move_front] at h
    exact ih hS h hM

lemma blocked (hw : w.Prime) (hs : Suitable w S) (hr : Below w r) (rh : High 1 r)
    (hp : p.Prime) (d : p ∈ D) (h : up x (pile w S D r)) : w*p ∉ x := by
  intro m
  obtain ⟨b,mb,dv⟩ := goes_into h m
  have big := grow hw.one_lt hp.one_lt
  simp only [pile,mem_add,mem_sum] at mb
  rcases mb with ⟨q,mq,u⟩|u
  · obtain ⟨hq,lt⟩ := hs q mq
    by_cases dd : q ∈ D
    · rw [if_pos dd] at u
      simp only [mem_cons,notMem_zero,or_false] at u
      have pw := hw.one_lt
      have pq := hq.one_lt
      have le := Nat.le_of_dvd (show 0 < b by omega) dv
      omega
    rw [if_neg dd] at u
    simp at u
    subst b
    have pq := (Nat.dvd_prime hq).mp ((Nat.mul_dvd_mul_iff_left hw.pos).mp dv)
    exact dd (((pq.resolve_left hp.ne_one) ▸ d))
  · have := Nat.le_of_dvd (show 0<b from lt_trans Nat.zero_lt_one (rh b u)) dv
    have := hr b u
    omega

lemma at_least_one (hw : w.Prime) (hs : Suitable w S) (hr : Below w r) (rh : High 1 r)
    (hx : High 1 x) (h : up (w ::ₘ x) (pile w S ∅ r)) :
    ∃ p ∈ S, w*p ∉ w ::ₘ x := by
  induction S using Finset.induction_on generalizing x with
  | empty =>
    rw [pile_empty] at h
    obtain ⟨b,m,v⟩ := goes_into h (mem_cons_self _ _)
    exact ((hr _ m).not_ge (Nat.le_of_dvd (Nat.zero_lt_of_lt (rh _ m)) v)).elim
  | @insert p S m ih =>
    by_cases u : w*p ∈ w ::ₘ x
    · have lt := grow hw.one_lt (hs p (by simp)).1.one_lt
      obtain ⟨s,rfl⟩ := exists_cons_of_mem ((mem_cons.mp u).resolve_left lt.ne')
      rw [cons_swap w (w*p),pile_no m (Finset.notMem_empty _)] at h
      have v := high_cons.mp hx
      have hS : Suitable w S := fun q z => hs q (by simp [z])
      obtain ⟨q,z,n⟩ := ih hS v.2
        (cancel_common (Nat.zero_lt_of_lt v.1) (high_cons.mpr ⟨hw.one_lt,v.2⟩) h)
      have ne : w*q ≠ w*p := fun e => m ((Nat.eq_of_mul_eq_mul_left hw.pos e) ▸ z)
      refine ⟨q,by simp [z],?_⟩
      rw [cons_swap w (w*p)]
      exact fun k => n ((mem_cons.mp k).resolve_left ne)
    exact ⟨p,by simp,u⟩

#print axioms expand_missing
#print axioms blocked
#print axioms at_least_one
end Slots

end
end FactorPoset.Filter
