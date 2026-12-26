import Example
import Stress

/-!
# Public claims and regression checks

This consumer imports the paper proof and the four deliberately invalid certificates.
All diagnostic commands live here so that ordinary imports stay quiet.
-/

open Seven Matrix

-- Access to this equation is generated lazily by Lean when a caller requests it.
#check Seven.edges.eq_1

example : Seven.edges.length = 7 := by simp [Seven.edges]

example (b : ℝ) (h : Seven.feasible b) : Six.feasible b :=
  Unified.deletion (b := b) h

example (D : Seven.Policy) (p : List ℕ) (h : Six.valid p) :
    Six.run (Unified.pull D Unified.widen) p = Unified.pull (Seven.run D p) Unified.keep :=
  Unified.run_eq (D := D) (p := p) h

namespace Unified.Opening

-- Evaluate the printed cubic at 5, then use the actual two observed coordinates.
example : ev ⬝ᵥ ![3, 2, 1, 1] = 29 := by decide +kernel

example (s : Seven.Sec) (r : Seven.Pad) (h : ev ⬝ᵥ s = 10) (hu : r 1 = 30) (hw : r 11 = 65) :
    (slot s r 2 2, slot s r 6 1) = (40, 28) := by
  rw [issued_pair, h, hu, hw]
  exact same_observation.2

end Unified.Opening

#check Seven.exact_complexity
#check Seven.optimal
#check Unified.exact_values
#check Unified.one_dealer
#check Unified.Opening.issued_pair
#print Seven.feasible
#print Seven.auth

#print axioms CsirmazAudit.FiniteScheme.access_growth
#print axioms CsirmazAudit.FiniteScheme.access_submod
#print axioms Six.lower
#print axioms Seven.lower
#print axioms Seven.cut
#print axioms Seven.sameIndex
#print axioms Seven.noCollision
#print axioms Seven.History.faithful
#print axioms Seven.History.all_orders
#print axioms Seven.History.same_information
#print axioms Seven.History.whole_cycle
#print axioms Seven.group_cover
#print axioms Seven.perfect
#print axioms Seven.policy_share_bound
#print axioms Seven.checkSum_ok
#print axioms Seven.check_ok
#print axioms Seven.concrete
#print axioms Seven.everySeating
#print axioms Seven.optimal
#print axioms Seven.exact_complexity
#print axioms Seven.rejectOmission
#print axioms Seven.rejectEmpty
#print axioms Seven.rejectClosing
#print axioms Seven.rejectBadPrivacy
#print axioms Unified.earlier
#print axioms Unified.restrictPerfect
#print axioms Unified.run_eq
#print axioms Unified.deletion
#print axioms Unified.path_minimum
#print axioms Unified.exact_values
#print axioms Unified.one_dealer
#print axioms Unified.Opening.issue
#print axioms Unified.Opening.observedPair
#print axioms Unified.Opening.same_observation
#print axioms Unified.Opening.issued_pair
