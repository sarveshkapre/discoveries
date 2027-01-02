import Sharing.Scalar.PayRows
import Sharing.Model.Reserves

/-! # Sending one additional field symbol

An ordinary event sets its last member's value. If it is a single
completion before the last arrival, the same value becomes that
participant's future anchor. The recursion therefore runs strictly
backwards in the arrival order. No future groups occur in the rule.
-/
namespace Extra
open Hyper Finset
noncomputable section
open scoped Classical
variable {n : ℕ} [NeZero n] {d : ℕ} {T : Family n} {e f p I : Edge n}
  {i j k v w : Fin n}
variable {F : Type} [Field F]

abbrev Seed (F : Type) (n d : ℕ) :=
  (Fin n → F) × (Edge n → Fin (d+1) → F)
abbrev Place (n : ℕ) := Unit ⊕ (ℕ × Fin n) ⊕ Edge n

def amount (T : Family n) (r : Seed F n d) (e : Edge n) :=
  ∑ p ∈ cross (left T e) (right T e), r.2 p (cut d (slot T d p e))

theorem earlier (a : Links T v) (m : i ∈ prev (first T v)) : i < v :=
  (in_prev.mp m).2.trans_eq (in_back.mp a.member).2

def anchor (T : Family n) (s : F) (r : Seed F n d) (v : Fin n) : F :=
  if _a : Links T v then s + amount T r (first T v) -
    ∑ i ∈ (prev (first T v)).attach, anchor T s r i.val
  else r.1 v
termination_by v.val
decreasing_by exact earlier _a i.property

def value (T : Family n) (s : F) (r : Seed F n d) (e : Edge n) : F :=
  if Joint T e then s - (∑ i ∈ left T e ∩ right T e, anchor T s r i) - amount T r e
  else s + amount T r e - ∑ i ∈ prev e, anchor T s r i

/-- A later group always has access to an old anchor. -/
theorem linked (a : Links T v) (s : F) (r : Seed F n d) :
    anchor T s r v = value T s r (first T v) := by
  have z : ¬Joint T (first T v) :=
    not_joint (by rwa [(in_back.mp a.member).2])
  rw [anchor,dif_pos a,value,if_neg z]
  rw [Finset.sum_attach (prev (first T v)) (anchor T s r)]

theorem fresh (a : ¬Links T v) (s : F) (r : Seed F n d) :
    anchor T s r v = r.1 v := by rw [anchor,dif_neg a]

def partners (v : Fin n) : Edge n := univ.filter fun i ↦ Early i ∧ Early v ∧ i ≠ v

/-- Send a fresh anchor separately only if positive capacity remains
and it is not already one of the event outputs. -/
def Own (T : Family n) (v : Fin n) (d : ℕ) :=
  #(back T v) < d ∧ ¬Links T v ∧ Early v

def places (T : Family n) (v : Fin n) (d : ℕ) : Finset (Place n) :=
  disjSum (if Own T v d then {()} else ∅)
    (disjSum (range (count T d v) ×ˢ partners v) (events T v))

def send (T : Family n) (v : Fin n) (s : F) (r : Seed F n d) : Place n → F
  | .inl _ => anchor T s r v
  | .inr (.inl (j,i)) => r.2 {v,i} (cut d j)
  | .inr (.inr e) => value T s r e

def Same (T : Family n) (I : Edge n) (s t : F) (r r' : Seed F n d) :=
  ∀ v ∈ I, ∀ l ∈ places T v d, send T v s r l = send T v t r' l

theorem history_amount (T : Family n) (l : last e ≤ v) (r : Seed F n d) :
    amount (past T v) r e = amount T r e := by
  simp only [amount,(seen_sides T l).1,(seen_sides T l).2,seen_slot T l]

theorem history_anchor (T : Family n) (l : w ≤ v) (s : F) (r : Seed F n d) :
    anchor (past T v) s r w = anchor T s r w := by
  induction w using WellFoundedLT.induction with
  | ind w ih =>
    by_cases h : Links T w
    · have e := (in_back.mp h.member).2
      have a := (seen_links T l).mpr h
      rw [anchor.eq_def (past T v) s r w,dif_pos a,anchor.eq_def T s r w,dif_pos h,seen_first T l,
        history_amount T (e.le.trans l)]
      congr 1
      refine sum_congr rfl (fun i _ ↦ ih _ (earlier h i.property) ((earlier h i.property).le.trans l))
    exact (fresh (mt (seen_links T l).mp h) s r).trans (fresh h s r).symm

theorem history_value (T : Family n) (l : last e ≤ v) (s : F) (r : Seed F n d) :
    value (past T v) s r e = value T s r e := by
  have j : Joint (past T v) e ↔ Joint T e := by
    exact seen_joint T l
  rw [value,value,(seen_sides T l).1,(seen_sides T l).2,history_amount T l]
  by_cases h : Joint T e
  · rw [if_pos (j.mpr h),if_pos h,joint_left h]
    congr 2
    exact sum_congr rfl fun i hi ↦ history_anchor T ((in_prev.mp (mem_inter.mp hi).1).2.le.trans l) _ _
  rw [if_neg (mt j.mp h),if_neg h]
  congr 1
  exact sum_congr rfl fun i hi ↦ history_anchor T ((in_prev.mp hi).2.le.trans l) _ _

theorem known (T : Family n) (v : Fin n) : places (past T v) v d = places T v d := by
  have h : Own (past T v) v d ↔ Own T v d := by
    rw [Own,Own,seen T le_rfl,seen_links T le_rfl]
  simp only [places,count,seen T le_rfl,seen_events T le_rfl,h]

theorem history (T : Family n) (v : Fin n) (s : F) (r : Seed F n d)
    (l : Place n) (m : l ∈ places T v d) :
    send (past T v) v s r l = send T v s r l := by
  rcases l with w|⟨j,i⟩|e
  · exact history_anchor T le_rfl _ _
  · rfl
  · simp only [places,inr_mem_disjSum] at m
    exact history_value T (in_back.mp (stored m)).2.le _ _

end
end Extra
