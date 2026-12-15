import Dual
namespace FactorPoset.Filter
open Multiset
open scoped Classical
noncomputable section

namespace Reverse
open FactorPoset.Filter.Tree
variable {x y z u v r s t : Bag} {w a b c d i j n : ℕ} {A B : Finset Bag}


def piece (s t : Bag) := (coeff s t:ℝ) * (value t:ℝ)

def spike (s : Bag) : ℝ := if card s = 1 then 1 else 0

theorem row (hs : High 1 s) (nz : s ≠ 0) :
    (value s:ℝ) + ∑ t ∈ cone s, piece s t = spike s := by
  have h : ∀ t : Bag, piece s t = if t=s then 0 else
      (Krow (peak s) t (s.erase (peak s)) : ℝ)*(value t:ℝ) := by
    intro t
    unfold piece coeff
    by_cases m : s=t
    · subst t;simp
    simp [m,Ne.symm m]
  have zero : piece s s = 0 := by simp [piece,coeff]
  rw [←Finset.sum_erase_add _ _ (mem_cone.mpr .refl),zero,add_zero]
  let w := peak s
  have e : s = w ::ₘ s.erase w := (cons_erase (top_mem nz)).symm
  generalize g : s.erase w = x at e
  have hx : High 1 (w ::ₘ x) := e ▸ hs
  have eq : ∑ t ∈ (cone s).erase s, piece s t =
      ∑ t ∈ (cone s).erase s, ((Krow w t x * value t:ℤ):ℝ) := by
    apply Finset.sum_congr rfl
    intro t m
    rw [h,if_neg (Finset.mem_erase.mp m).1,Int.cast_mul,←g]
  rw [eq,e]
  by_cases l : 0<card x
  · rw [Krow_rec (high_cons.mp hx).1 (high_cons.mp hx).2 l,Int.cast_neg,Int.cast_sum,
      neg_add_cancel,spike,if_neg (by rw [card_cons];omega)]
  have z := card_eq_zero.mp (Nat.eq_zero_of_not_pos l)
  rw [z]
  have em : (cone (w ::ₘ 0)).erase (w ::ₘ 0) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro t m
    obtain ⟨ne,k⟩ := Finset.mem_erase.mp m
    have u := mem_cone.mp k
    exact ne (up_same u (by have o := nonzero_up (by simp) u; simp; omega)).symm
  rw [em,Finset.sum_empty,singleton_value];simp [spike]

variable (G : Bag → Bag → Prop)

def signed (s : Bag) :=
  ∑ t ∈ (cone s).filter (fun t => ¬G s t), piece s t

def accepted (s t : Bag) : ℝ := if G s t then piece s t else 0

theorem split_row (hs : High 1 s) (nz : s ≠ 0) :
    (value s:ℝ) + signed G s + ∑ t ∈ cone s, accepted G s t = spike s := by
  rw [signed,accepted_sum,add_right_comm,add_assoc,
    Finset.sum_filter_add_sum_filter_not, row hs nz]
where
  accepted_sum : ∑ t ∈ cone s, accepted G s t =
      ∑ t ∈ (cone s).filter (G s), piece s t := by
    simp only [accepted,Finset.sum_filter]

lemma extend_sum (nz : s ≠ 0) (m : s ∈ cone x) :
    ∑ t ∈ cone s, accepted G s t = ∑ t ∈ cone x, accepted G s t := by
  apply Finset.sum_subset (fun _ k => mem_cone.mpr ((mem_cone.mp m).trans (mem_cone.mp k)))
  intro t _ n
  have z : coeff s t = 0 := by_contra fun h => n (mem_cone.mpr (reaches nz h).1)
  simp [accepted,piece,z]

#print axioms split_row
end Reverse

end
end FactorPoset.Filter
