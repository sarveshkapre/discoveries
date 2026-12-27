import ShiftMain
import ShiftSiblings
import ShiftThree

/-! A caller sees increasing row lengths minus one. In particular (9,4)
becomes [3,8]. No size or number of rows is an input to reconstruction. -/
open Shift

example : census [3,8] 3 = 28 ∧ census [4,7] 3 = 27 := by decide

example {v : Word} (g : Good v) (e : ∀ n, census v n = census [3,8] n) :
    v = [3,8] :=
  shifted_census g (by decide) e

example {u v : Word} (a : u ∈ kids [3,7]) (b : v ∈ kids [3,7])
    (t : Twin 31 u v) : u = v :=
  sibling_depth (by decide) a b t

example : ¬Twin 3 [3,8] [4,7] := by
  intro h
  exact (by decide : census [3,8] 3 ≠ census [4,7] 3) (h.census_eq (by decide) (by decide))

#print axioms Shift.sibling_depth
#print axioms Shift.linear_depth
#print axioms Shift.shifted_census
#print axioms Shift.first_difference
#print axioms Shift.three_counts
