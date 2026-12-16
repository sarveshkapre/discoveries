import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Action.Defs

/-!
A row is the signed count of traversals of the thirteen chords.
The two lists are paired from the left. Padding with trailing zeroes
does not change any evaluation. All uses below have length thirteen.
-/
namespace Markstrom
abbrev Row := List ℤ

def rowAdd : Row → Row → Row
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x+y)::rowAdd xs ys

def rowNeg : Row → Row
  | [] => []
  | x::xs => (-x)::rowNeg xs

variable {A : Type} [AddCommGroup A]

def voltage : List A → Row → A
  | [], _ => 0
  | _, [] => 0
  | x::xs, a::r => a • x + voltage xs r

def ZeroAt (x : List A) (a : Row) := voltage x a = 0

theorem voltage_add (x : List A) (a b : Row) :
    voltage x (rowAdd a b) = voltage x a + voltage x b := by
  induction x generalizing a b with
  | nil => simp [voltage]
  | cons x xs ih =>
    cases a with
    | nil => simp [voltage,rowAdd]
    | cons a u =>
      cases b with
      | nil => simp [voltage,rowAdd]
      | cons b v =>
        simp only [voltage,rowAdd,ih,add_zsmul]
        exact add_add_add_comm _ _ _ _

theorem voltage_neg (x : List A) (a : Row) :
    voltage x (rowNeg a) = -voltage x a := by
  induction x generalizing a with
  | nil => simp [voltage]
  | cons x xs ih =>
    cases a with
    | nil => simp [voltage,rowNeg]
    | cons a u => simp [voltage,rowNeg,ih,neg_zsmul,add_comm]

variable {x : List A} {a b : Row}

theorem join (h : ZeroAt x a) (g : ZeroAt x b) : ZeroAt x (rowAdd a b) := by
  unfold ZeroAt at *
  rw [voltage_add,h,g,zero_add]

theorem flip (h : ZeroAt x a) : ZeroAt x (rowNeg a) := by
  unfold ZeroAt at *
  rw [voltage_neg,h,neg_zero]

theorem reindex (h : ZeroAt x a) (w : a = b) : ZeroAt x b := w ▸ h

theorem connector {a b : A} (ha : a ≠ 0) (hb : b ≠ 0)
    (p : a ≠ b) (q : a ≠ -b) :
    a + b ≠ 0 ∧ a + b ≠ a ∧ a + b ≠ b ∧ a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b := by
  refine ⟨fun h => q (eq_neg_of_add_eq_zero_left h),?_,?_,ha,hb,p⟩
  · intro h
    exact hb (add_left_cancel (h.trans (add_zero a).symm))
  · intro h
    exact ha (add_right_cancel (h.trans (zero_add b).symm))

theorem three_paths {p q r : A} (pq : p ≠ q) (pr : p ≠ r) (rq : r ≠ q) :
    p - q ≠ 0 ∧ r - q ≠ 0 ∧ p - q ≠ r - q ∧
    p ≠ p - q + r ∧ p - q + r ≠ r ∧ p ≠ r := by
  refine ⟨sub_ne_zero.mpr pq,sub_ne_zero.mpr rq,?_,?_,?_,pr⟩
  · intro h
    apply pr
    simpa only [sub_add_cancel] using congrArg (fun y => y + q) h
  · intro h
    exact rq (add_left_cancel (h.symm.trans (sub_add_cancel p q).symm))
  · intro h
    exact sub_ne_zero.mpr pq (add_right_cancel (h.trans (zero_add r).symm))

#print axioms connector
#print axioms three_paths
#print axioms voltage_add
#print axioms voltage_neg
#print axioms join
#print axioms flip
#print axioms reindex

end Markstrom
