import Expansion
import Mathlib.Tactic.LinearCombination
namespace NestedCut.Four
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


def s : ℝ := Real.sqrt 2 - 1
def R : ℝ := 1 + 2 * Real.sqrt 2
def bound : ℝ := (5 + 4 * Real.sqrt 2) / 14

lemma sqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma s_pos : 0 < s := by
  unfold s
  nlinarith [sqrt_sq, Real.sqrt_nonneg 2]
lemma s_eq : s^2 + 2*s = 1 := by
  unfold s
  linarith [sqrt_sq]
lemma R_pos : 0 < R := by
  unfold R
  linarith [Real.sqrt_nonneg 2]

def defect (F : RealRule) : ℝ :=
  2*s * (1 + ip (A F) (D F) - (ip (A F) (B F) + ip (B F) (D F))) +
  2*s * (1 + ip (A F) (D F) - (ip (A F) (C F) + ip (C F) (D F))) +
  s^2 * (2 + ip (A F) (D F) - (ip (A F) (B F) + ip (B F) (C F) + ip (C F) (D F)))

lemma defect_nonneg {F : RealRule} (hf : BorelRule F) : 0 ≤ defect F := by
  have ht : 0 ≤ 2*s := by linarith [s_pos]
  exact add_nonneg (add_nonneg
    (mul_nonneg ht (sub_nonneg.mpr (path2 (mA hf) (mB hf) (mD hf))))
    (mul_nonneg ht (sub_nonneg.mpr (path2 (mA hf) (mC hf) (mD hf)))))
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (path3 (mA hf) (mB hf) (mC hf) (mD hf))))

/-- The gap is a conditional square and three weighted path deficits. -/
theorem identity {F : RealRule} (hf : BorelRule F) :
    energy (mix F s) + defect F = 2 * R * (bound - 2 * prob F) := by
  rw [expansion hf]
  calc
    _ = 2 + (3 + 2*s) * ip (A F) (D F) := by
      unfold form defect
      linear_combination (2 + ip (A F) (D F) - ip (A F) (B F) - ip (C F) (D F)) * s_eq
    _ = _ := by
      rw [ipAD hf]
      unfold s R bound
      linear_combination (-8/7) * sqrt_sq

theorem rule_bound {F : RealRule} (hf : BorelRule F) : 2 * prob F ≤ bound := by
  have h := add_nonneg (energy_nonneg (mix F s)) (defect_nonneg hf)
  rw [identity hf] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (by linarith [R_pos]))

theorem upper : 2 * lambda3 ≤ (5 + 4 * Real.sqrt 2) / 14 := by
  have h : lambda3 ≤ bound / 2 := by
    apply csSup_le
    · exact nonempty_model
    · rintro _ ⟨F,hf,rfl⟩
      linarith [rule_bound hf]
  change 2 * lambda3 ≤ bound
  linarith

theorem decimal : 2 * lambda3 < 761203874964 / 1000000000000 := by
  have h : Real.sqrt 2 < 14142135623731 / 10000000000000 := by nlinarith [sqrt_sq]
  linarith [upper]
#print axioms identity
#print axioms rule_bound
#print axioms upper
#print axioms decimal

end
end NestedCut.Four
