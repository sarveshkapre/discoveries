import Sharing.Vector.Code

/-! # All a packet ever uses is the current report -/

namespace VectorSharing
open Hyper Finset
open Extra (Early Links)
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d : ℕ} {T : Family n} {e f : Day n} {A B p I : Edge n}
    {i j k v w : Fin n}
    {c l : Channel}
    {F : Type} [Field F]
variable {s t β : Vec F} {r r' : Seed F n d}
open Extra (Own partners)

theorem seen_side (T : Family n) (A : Edge n) (l : time e ≤ v) :
    side (past T v) e A = side T e A := by
  simp only [side,Extra.seen_links T l]

theorem seen_pairs (T : Family n) (l : time e ≤ v) (c : Channel) :
    pairs (past T v) e c = pairs T e c := by
  ext p
  simp only [pairs,mem_filter,L,R,Allowed,Multiple,seen_side T _ l]

theorem history_amount (T : Family n) (l : time e ≤ v) (r : Seed F n d) (c : Channel) :
    amount (past T v) r e c = amount T r e c := by
  simp only [amount,seen_pairs T l,seen_slot T l]

theorem history_anchor (T : Family n) (l : w ≤ v) (s : Vec F) (r : Seed F n d) :
    anchor (past T v) s r w = anchor T s r w := by
  induction w using WellFoundedLT.induction with
  | ind w ih =>
    by_cases h : Links T w
    · have lt : time (single T w) ≤ v := by rwa [single_time h]
      have h' := (Extra.seen_links T l).mpr h
      have eq : single (past T v) w = single T w := by simp [single,Extra.seen_first T l]
      rw [anchor.eq_def (past T v) s r w,dif_pos h',anchor.eq_def T s r w,dif_pos h,eq,
        Extra.seen_first T l,history_amount T lt]
      congr 1
      exact sum_congr rfl (fun i _ ↦ ih _ (earlier h i.property) ((earlier h i.property).le.trans l))
    exact (fresh (mt (Extra.seen_links T l).mp h) s r).trans (fresh h s r).symm

theorem history_value (T : Family n) (m : e ∈ batch T v) (s : Vec F) (r : Seed F n d)
    (c : Channel) : value (past T v) s r e c = value T s r e c := by
  have h := Occurs.of_batch m
  have l := (starts m).le
  have left : L (past T v) e c = L T e c := seen_side T _ l
  have right : R (past T v) e c = R T e c := seen_side T _ l
  rw [value,value,left,right,history_amount T l]
  by_cases j : e.Joint
  · rw [if_pos j,if_pos j]
    congr 2
    apply sum_congr rfl
    intro i u
    have old : i ∈ prev (e.left c) := by
      have x := (mem_inter.mp u).1
      rwa [L,side,if_neg (h.distinct j)] at x
    exact history_anchor T (((in_prev.mp old).2.le.trans_eq
      (h.part (e.left_mem c)).2).trans l) s r
  rw [if_neg j,if_neg j]
  congr 1
  exact sum_congr rfl fun i u ↦ history_anchor T ((in_prev.mp u).2.le.trans l) _ _

end
end VectorSharing
