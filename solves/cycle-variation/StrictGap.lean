import Double
namespace NestedCut.Four.Rect
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


def ceiling : ℝ := bound - 0.000004/R

theorem all_rules {F : RealRule} (hf : BorelRule F) : 2 * prob F ≤ ceiling := by
  have hc := compressed hf
  have he := positive hc (sorted hf)
  have hd := defect_nonneg hc
  have hi := identity hc
  have hp : 2 * prob (compress F) ≤ ceiling := by
    unfold ceiling
    rw [le_sub_comm, div_le_iff₀ R_pos]
    linarith only [he,hd,hi]
  linarith only [hp,compression hf]

theorem upper_rectangles : 2 * lambda3 ≤ bound - 0.000004/R := by
  have h : lambda3 ≤ ceiling / 2 := by
    apply csSup_le nonempty_model
    rintro _ ⟨F,hf,rfl⟩
    linarith [all_rules hf]
  change 2 * lambda3 ≤ ceiling
  linarith

theorem upper_decimal : 2 * lambda3 < 0.761202830149 := by
  apply lt_of_le_of_lt upper_rectangles
  rw [sub_lt_comm,lt_div_iff₀ R_pos]
  unfold bound R
  have hr : 1414213562373 / 1000000000000 < Real.sqrt 2 := by
    nlinarith [sqrt_sq,Real.sqrt_nonneg 2]
  linarith only [hr,sqrt_sq]

theorem strict : 2 * lambda3 < bound :=
  lt_of_le_of_lt upper_rectangles (sub_lt_self _ (div_pos (by norm_num) R_pos))

#print axioms all_rules
#print axioms upper_rectangles
#print axioms upper_decimal
#print axioms strict

end
end NestedCut.Four.Rect
