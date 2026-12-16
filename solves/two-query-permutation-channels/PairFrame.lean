import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Scalar implications for the pair frame and the pivot example.
The conditional expectation and limit arguments are in the paper. -/
namespace PairFrame

theorem frame {n m a b v : ℝ} (hn : 3 < n)
    (mdef : m = a + 2 * a / (n-2) + (a + b) / ((n-2)*(n-3))) (cross : b ≤ a)
    (sq : a*a ≤ m*v) (hv : 0 ≤ v) :
    a ≤ (n-1)/(n-3) * v := by
  have hn3 : 0 < n-3 := by linarith
  have hn2 : 0 < n-2 := by linarith
  have hr : 0 < (n-1)/(n-3) := div_pos (by linarith) hn3
  by_cases ha : a ≤ 0
  · exact ha.trans (mul_nonneg hr.le hv)
  have hm : m ≤ a * ((n-1)/(n-3)) := by
    rw [mdef]
    field_simp
    linarith
  have hm' := mul_le_mul_of_nonneg_right hm hv
  rw [mul_assoc] at hm'
  exact le_of_mul_le_mul_left (sq.trans hm') (by linarith)

theorem five {n l : ℝ} (hn : 6 ≤ n)
    (cap : l ≤ n^2/((n-1)*(n-2))) :
    l / (5-n/(n-1)) + (2*(n-1)/(n-3))*(1-l/n)/5 ≤ 1 := by
  have pn : 0 < n := by linarith
  have p1 : 0 < n-1 := by linarith
  have p2 : 0 < n-2 := by linarith
  have p3 : 0 < n-3 := by linarith
  have p4 : 0 < 4*n-5 := by linarith
  rw [show 5-n/(n-1) = (4*n-5)/(n-1) by field_simp; ring]
  have lin : 0 ≤ 5*n^2-23*n+10 := by nlinarith
  have h := mul_le_mul_of_nonneg_right cap lin
  have term : 0 ≤ 7*n^3 - 68*n^2 + 189*n - 130 := by
    have p : 0 ≤ (n-6)^3 := pow_nonneg (by linarith) _
    nlinarith [sq_nonneg (n-6)]
  have p4' : 0 < n*4-5 := by linarith
  field_simp at h
  have z : l*(n-1)*(5*n^2-23*n+10) ≤ n*(4*n-5)*(3*n-13) := by
    apply le_of_mul_le_mul_right _ p2
    linarith only [h, mul_nonneg pn.le term]
  field_simp
  linarith only [z]

/-- Testing the limiting pivot pencil (ordinary first read, normalized
    load times the value) in the direction (1,phi) gives phi squared. -/
theorem pivot {p : ℝ} (golden : p*p = p+1) :
    1 + 2*p + 2*p^2 = (1+p)*(1+p^2) := by
  nlinarith [congrArg (fun x => p*x) golden]

end PairFrame
#print axioms PairFrame.frame
#print axioms PairFrame.five
#print axioms PairFrame.pivot
