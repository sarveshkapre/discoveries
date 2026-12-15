import FiniteCuts
namespace NestedCut.Four.Rect
open MeasureTheory Set Filter
noncomputable section
set_option maxHeartbeats 1500000


variable {n : ℕ}

theorem separation (hn : 4 ≤ n) :
    2 * lambda3 + 0.000004/R ≤ SDP.stronger n ∧ SDP.stronger n ≤ SDP.optimum n :=
  ⟨(le_sub_iff_add_le.mp upper_rectangles).trans (SDP.squeeze hn).1, (SDP.squeeze hn).2⟩

lemma count_lower (hn : 4 ≤ n) :
    ((n:ℝ) - 6)*n^3 ≤ SDP.count (Fin n) := by
  have h4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  rw [distinct_count hn]
  linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n)
    (show 0 ≤ 11*(n:ℝ) - 6 by linarith)]

theorem scaled_bound (hn : 4 ≤ n) (f : Coloring n) :
    binaryScore f * SDP.count (Fin n) ≤ ceiling * (n:ℝ)^4 :=
  (extension hn f).trans (mul_le_mul_of_nonneg_right
    (all_rules (lift_borel (show 0 < n by omega) f)) (by positivity))

lemma finite_strict (hn : 4371321 ≤ n) (f : Coloring n) : binaryScore f < bound := by
  have hn' : (4371321:ℝ) ≤ n := by exact_mod_cast hn
  have h4 : 4 ≤ n := by omega
  have h0 : (0:ℝ) < n := by linarith
  have hb : 0 ≤ bound := by unfold bound; positivity
  have hr := R_pos
  have hm : 6 * bound < (0.000004 / R) * n := by
    rw [div_mul_eq_mul_div,lt_div_iff₀ hr]
    have ht : Real.sqrt 2 < 1.414214 := by nlinarith [sqrt_sq]
    have hq := SDP.scale_eq
    unfold R at *
    linarith only [hq,hn',ht]
  have hg : ceiling * (n:ℝ)^4 < bound * SDP.count (Fin n) := by
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (count_lower h4) hb)
    unfold ceiling
    linarith only [mul_lt_mul_of_pos_right hm (pow_pos h0 3)]
  exact lt_of_mul_lt_mul_right ((scaled_bound h4 f).trans_lt hg)
    (SDP.count_pos (α:=Fin n) (by simpa using h4)).le

/-- The two vector programs strictly beat every sign assignment for these alphabet sizes. -/
theorem finite_gap (hn : 4371321 ≤ n) (f : Coloring n) :
    binaryScore f < SDP.stronger n ∧ SDP.stronger n ≤ SDP.optimum n := by
  have h := SDP.squeeze (n:=n) (by omega)
  exact ⟨(finite_strict hn f).trans_le h.1,h.2⟩

#print axioms separation
#print axioms scaled_bound
#print axioms finite_gap

end
end NestedCut.Four.Rect
