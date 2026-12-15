import Twist
namespace NestedCut.Four.Rect
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


abbrev rt := Real.sqrt 2
def pos (x : ℝ) : Bool := decide (0 ≤ x)
def lin (w x y : ℝ) := rt * x - w - y

lemma signed_moves (r s : ℝ) (hr : r ≠ 0) :
    path (pos r) (pos s) (pos (-r-rt*s)) (pos (rt*r+s)) (pos (-r)) = 3 := by
  have ht : 1 < rt := by unfold rt; nlinarith [sqrt_sq,Real.sqrt_nonneg 2]
  have b (x : ℝ) : (0 ≤ x ∧ x ≤ rt*x) ∨ (x < 0 ∧ rt*x ≤ x) := by
    rcases le_or_gt 0 x with h|h
    · left; exact ⟨h,by nlinarith⟩
    · right; exact ⟨h,by nlinarith⟩
  have br : (0 < r ∧ r < rt*r) ∨ (r < 0 ∧ rt*r < r) := by
    rcases lt_or_gt_of_ne hr with h|h
    · right; exact ⟨h,by nlinarith⟩
    · left; exact ⟨h,by nlinarith⟩
  have py {u : ℝ} (h : 0 ≤ u) : pos u = true := by simp [pos,h]
  have pn {u : ℝ} (h : u < 0) : pos u = false := by simp [pos,h.not_ge]
  rcases br with ⟨hr1,hr2⟩|⟨hr1,hr2⟩ <;>
    first | rw [py hr1.le,pn (neg_lt_zero.mpr hr1)] | rw [pn hr1,py (neg_nonneg.mpr hr1.le)]
  all_goals
    rcases b s with ⟨hs1,hs2⟩|⟨hs1,hs2⟩ <;>
    first | rw [py hs1] | rw [pn hs1]
  all_goals
    rcases le_or_gt 0 (-r-rt*s) with hc|hc <;>
    first | rw [py hc] | rw [pn hc]
  all_goals
    rcases le_or_gt 0 (rt*r+s) with hd|hd <;>
    first | rw [py hd] | rw [pn hd]
  all_goals norm_num [path,step] <;> linarith

lemma residuals (w x y z : ℝ) (hr : lin w x y ≠ 0) :
    path (pos (lin w x y)) (pos (lin x y z)) (pos (lin y z (-w)))
      (pos (lin z (-w) (-x))) (pos (lin (-w) (-x) (-y))) = 3 := by
  have a : lin y z (-w) = -lin w x y - rt * lin x y z := by
    unfold lin rt
    linear_combination y * sqrt_sq
  have b : lin z (-w) (-x) = rt * lin w x y + lin x y z := by
    unfold lin rt
    linear_combination -x * sqrt_sq
  have c : lin (-w) (-x) (-y) = -lin w x y := by unfold lin; ring
  rw [a,b,c]
  exact signed_moves _ _ hr

end
end NestedCut.Four.Rect
