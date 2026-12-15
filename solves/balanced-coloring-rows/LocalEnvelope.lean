import Mathlib

/-! The numerical step from one-color sparsity to the row budgets.
    Doubled edge counts are used in the first two lemmas. -/
namespace LocalEnvelope

theorem surplus (s r target others : ℝ)
    (sum : target + others = (s*r+1)*(s*r))
    (low : (r-1)*(r*s*(s-1)+2*s+2*(s-1)) ≤ others) :
    target - (s*r*(r-1)+2*r) ≤ r*s*(s-3)+4*s-2 := by
  linarith

theorem threshold (s r : ℝ) (hs : 5 ≤ s)
    (hr : 7*s*(s-3)+2 ≤ r) :
    72 ≤ r ∧ 7*(r*s*(s-3)+4*s-2) ≤ r^2 := by
  have h : 72 ≤ r := by nlinarith
  constructor
  · exact h
  · nlinarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ r by linarith)]

theorem accounting (E M Z S : ℝ)
    (cost : M ≤ E) (spread : 1 ≤ S)
    (identity : 2*Z + S = 2*E+2*M+1) :
    Z ≤ 2*E := by linarith

theorem row (r d M : ℝ) (hr : 72 ≤ r) (hm : 14*M ≤ r^2)
    (hd : (r-1)*d ≤ M) (hneg : -(r-1)*d ≤ M) :
    -(73/1000)*r ≤ d ∧ d ≤ 73/1000*r := by
  have h : M ≤ (r-1)*(73/1000*r) := by nlinarith
  constructor
  · apply le_of_mul_le_mul_left _ (show 0 < r-1 by linarith)
    linarith
  · exact le_of_mul_le_mul_left (hd.trans h) (by linarith)

theorem leftover (r Z h : ℝ) (hr : 72 ≤ r) (hz : 7*Z ≤ r^2)
    (arrival : h*r ≤ 4*Z) : h < r-1 := by
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ r by linarith)
  nlinarith

theorem packing (r s k : ℕ) (hr : 7*s*(s-3)+2 ≤ r)
    (hks : k ≤ s) :
    7*k*(k-3)+2 ≤ r := by
  exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul (by gcongr)
    (Nat.sub_le_sub_right hks 3)) _) hr

#print axioms surplus
#print axioms threshold
#print axioms accounting
#print axioms row
#print axioms leftover
#print axioms packing
end LocalEnvelope
