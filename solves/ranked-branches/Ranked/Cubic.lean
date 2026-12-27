import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# An upper cubic for a fractional power

The derivative of the ratio between the cubic and the function
is nonnegative. All terms of degree less than three cancel.
-/

noncomputable section
open Real Set
namespace Ranked

def cubic (s y : ℝ) :=
  1 - s*y - s*(1-s)/2*y^2 - s*(1-s)*(2-s)/6*y^3

private theorem deriv_cubic (s y : ℝ) :
    HasDerivAt (cubic s) (-s - s*(1-s)*y - s*(1-s)*(2-s)/2*y^2) y := by
  have d := hasDerivAt_id' y
  convert! (((d.const_mul s).const_sub 1).sub ((d.pow 2).const_mul (s*(1-s)/2))).sub
    ((d.pow 3).const_mul (s*(1-s)*(2-s)/6)) using 1
  all_goals first | rfl | ring

private theorem deriv_ratio (s y : ℝ) (h : y < 1) :
    HasDerivAt (fun x => cubic s x * (1-x)^(-s))
      (s*(1-s)*(2-s)*(3-s)/6*y^3 * (1-y)^(-s-1)) y := by
  have hy : 0 < 1-y := sub_pos.mpr h
  have d := ((hasDerivAt_id' y).const_sub 1).rpow_const (p := -s) (Or.inl hy.ne')
  convert! (deriv_cubic s y).mul d using 1
  rw [show (1-y)^(-s) = (1-y)^(-s-1)*(1-y) by
    rw [← Real.rpow_add_one hy.ne', sub_add_cancel]]
  unfold cubic
  ring

/-- A one-sided bound. It holds up to the open endpoint y=1. -/
theorem rpow_le_cubic {s y : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hy : 0 ≤ y) (hy' : y < 1) : (1-y)^s ≤ cubic s y := by
  let f := fun x : ℝ => cubic s x * (1-x)^(-s)
  have mono : MonotoneOn f (Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
    · exact fun x h => (deriv_ratio s x h.2).continuousAt.continuousWithinAt
    · exact fun x h => (deriv_ratio s x (interior_subset h).2).differentiableAt.differentiableWithinAt
    intro x hx
    rw [(deriv_ratio s x (interior_subset hx).2).deriv]
    have a := sub_nonneg.mpr hs'
    have b : 0 ≤ 2-s := by linarith
    have c : 0 ≤ 3-s := by linarith
    have p : 0 < 1-x := sub_pos.mpr (interior_subset hx).2
    have p' : 0 ≤ x := (interior_subset hx).1
    positivity
  have cmp := mono ⟨le_refl _, zero_lt_one⟩ ⟨hy, hy'⟩ hy
  have p := sub_pos.mpr hy'
  have e : f 0 = 1 := by simp [f, cubic]
  rw [e, show f y = cubic s y * (1-y)^(-s) from rfl, rpow_neg p.le, ← div_eq_mul_inv,
    one_le_div (by positivity)] at cmp
  exact cmp

end Ranked
