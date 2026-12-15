import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/- The combinatorial meaning of these integer parameters is established
in the paper. We prove the extremal comparison after conditioning on the
two exceptional arcs. All variables are exact, with no search limit. -/
namespace MissingRows
structure Counts where
  m : ℤ
  R : ℤ
  H : ℤ
  G : ℤ
  hm : 4 ≤ m
  hr : 0 < R
  hh : 2*R < H
  hg : G < H

namespace Counts
variable (c : Counts)
def d := c.m-1
def s := 2*c.R + (c.m-2)*c.H
def T := c.m * c.R
def gap := (c.m-3)*c.R + (c.m-4)*(c.H-2*c.R)

theorem pos : 0 < c.gap := by
  exact add_pos_of_pos_of_nonneg
    (mul_pos (by linarith [c.hm]) c.hr)
    (mul_nonneg (by linarith [c.hm]) (by linarith [c.hh]))

theorem one_extra : c.gap < c.s - c.T := by
  unfold gap s T
  linarith [c.hh, c.hr]

variable {α : Type*} [DecidableEq α]
/-- Number remaining after forcing y → a and t → b in the smaller graph. -/
def joint (y t a b : α) : ℤ :=
  if a = t ∧ b = y then 2*c.R
  else if a = t ∨ b = y ∨ a = b then c.H
  else c.G

theorem joint_le (y t a b : α) : c.joint y t a b ≤ c.H := by
  unfold joint
  split
  · exact c.hh.le
  · split
    · exact le_rfl
    · exact c.hg.le

def adjust (test : Prop) [Decidable test] (j : ℤ) : ℤ :=
  c.s - c.T + c.R + (if test then c.R else 0) - j

/-- Total deficit when both y and t are permitted to use the special
vertex. Its own omission points to r. -/
def deficit (y t a b r : α) : ℤ :=
  let e : ℤ := if r = y ∨ r = t then 1 else 2
  2*c.s - c.d * c.joint y t a b - (c.d-e)*c.H - 2*e*c.R
    + (if r = y then 0 else c.adjust (b=y) (c.joint y t r b))
    + (if r = t then 0 else c.adjust (a=t) (c.joint y t a r))

theorem swap (y t a b r : α) :
    c.deficit y t a b r = c.deficit t y b a r := by
  have sym (i j : α) : c.joint y t i j = c.joint t y j i := by
    simp only [joint, and_comm, or_left_comm, eq_comm]
  have o : (r = y ∨ r = t) = (r = t ∨ r = y) := propext or_comm
  unfold deficit
  simp only [sym, o]
  ring

theorem on_triangle {y t a b : α} (h : y ≠ t) :
    c.deficit y t a b y = c.gap +
      c.d * (c.H - c.joint y t a b) +
      (if a=t then c.H-c.R else 0) := by
  have j : c.joint y t a y = if a=t then 2*c.R else c.H := by
    simp [joint]
  simp only [deficit, true_or, if_true, if_neg h, adjust, j]
  unfold gap d s T
  split <;> ring

theorem on_triangle_test {y t a b : α} (h : y ≠ t) :
    c.gap ≤ c.deficit y t a b y ∧
    (c.deficit y t a b y = c.gap ↔ a ≠ t ∧ (b = y ∨ b = a)) := by
  rw [c.on_triangle h]
  have hd : 0 < c.d := by unfold d; linarith [c.hm]
  have weak := mul_nonneg hd.le (sub_nonneg.mpr (c.joint_le y t a b))
  by_cases ht : a = t
  · rw [if_pos ht]
    constructor
    · linarith [c.hr, c.hh]
    · exact iff_of_false (by linarith [c.hr, c.hh]) (fun hh => hh.1 ht)
  rw [if_neg ht]
  by_cases hub : b = y ∨ b = a
  · have hj : c.joint y t a b = c.H := by
      simp only [joint, ht, false_and, if_false, false_or]
      exact if_pos (hub.imp_right Eq.symm)
    simp [hj,ht,hub]
  have hj : c.joint y t a b = c.G := by
    have ne : ¬(b = y ∨ a = b) := fun h' => hub (h'.imp_right Eq.symm)
    simp [joint,ht,ne]
  rw [hj]
  have pos := mul_pos hd (sub_pos.mpr c.hg)
  exact ⟨by linarith, iff_of_false (by linarith) (fun hh => hub hh.2)⟩

theorem outside {y t a b r : α} (hy : r ≠ y) (ht : r ≠ t) :
    c.gap < c.deficit y t a b r := by
  have hj := mul_nonneg (show 0 ≤ c.d by unfold d; linarith [c.hm])
    (sub_nonneg.mpr (c.joint_le y t a b))
  have h1 : 0 ≤ (if b=y then c.R else 0) := by split <;> linarith [c.hr]
  have h2 : 0 ≤ (if a=t then c.R else 0) := by split <;> linarith [c.hr]
  have gain := mul_nonneg (show 0 ≤ c.m - 2 by linarith [c.hm]) (sub_nonneg.mpr c.hh.le)
  have keep := mul_pos (show 0 < c.m-3 by linarith [c.hm]) c.hr
  simp only [deficit, hy, ht, or_self, if_false, adjust]
  unfold d at hj
  unfold gap d s T
  linarith [c.joint_le y t r b,c.joint_le y t a r]

theorem classify {y t : α} (h : y ≠ t) (a b r : α) :
    c.gap ≤ c.deficit y t a b r ∧
    (c.deficit y t a b r = c.gap ↔
      (r = y ∧ a ≠ t ∧ (b = y ∨ b = a)) ∨
      (r = t ∧ b ≠ y ∧ (a = t ∨ a = b))) := by
  by_cases hy : r = y
  · subst r
    simpa [h] using c.on_triangle_test (a:=a) (b:=b) h
  by_cases ht : r = t
  · subst r
    rw [c.swap]
    simpa [hy] using c.on_triangle_test (a:=b) (b:=a) h.symm
  have g := c.outside (a:=a) (b:=b) hy ht
  exact ⟨g.le, iff_of_false g.ne' (by simp [hy,ht])⟩

#print axioms pos
#print axioms one_extra
#print axioms classify
end Counts
end MissingRows
