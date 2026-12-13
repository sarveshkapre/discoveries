module

public import RealCut

@[expose] public section

/-! A lower bound for the supremum in Majer and Novaga, arXiv:2604.14671,
equations (1)-(2), restricted to Borel representatives, with iterated integrals.
The variables w,x,y,z are independent uniform reals on the unit interval. -/

namespace NestedCut
open MeasureTheory
noncomputable section

def lambda3 : ℝ := sSup {v : ℝ | ∃ F : RealRule, BorelRule F ∧ prob F = v}

lemma integral_le_one (g : ℝ → ℝ) (h : ∀ x, g x ≤ 1) :
    (∫ x in (0:ℝ)..1, g x) ≤ 1 := by
  by_cases hg : IntervalIntegrable g volume 0 1
  · have H := intervalIntegral.integral_mono_on (μ := volume) (g := fun _ => (1:ℝ))
      zero_le_one hg intervalIntegrable_const (fun x _ => h x)
    simpa using H
  · rw [intervalIntegral.integral_undef hg]
    exact zero_le_one

lemma prob_le_one (F : RealRule) : prob F ≤ 1 := by
  unfold prob
  refine integral_le_one _ (fun w => integral_le_one _ (fun x =>
    integral_le_one _ (fun y => integral_le_one _ (fun z => ?_))))
  unfold oneZero
  split <;> norm_num

lemma prob_le_lambda3 {F : RealRule} (hF : BorelRule F) : prob F ≤ lambda3 := by
  apply le_csSup _ (show prob F ∈ {v : ℝ | ∃ G : RealRule, BorelRule G ∧ prob G = v}
    from ⟨F,hF,rfl⟩)
  refine ⟨1, ?_⟩
  rintro _ ⟨G,_,rfl⟩
  exact prob_le_one G

def rule24 : RealRule := liftRule (build split24) (2^24)

theorem rule24_borel : BorelRule rule24 := lift_borel _ _

theorem real_probability :
    2 * prob rule24 = (7515032648293890964316268335:ℝ) / 9903520314283042199192993792 := by
  have hh := directed_twice (build split24) (2^24)
  rw [cuts24] at hh
  have h : directed (build split24) (2^24) = 30060130593175563857265073340 := by omega
  unfold rule24
  rw [lift_value _ (by norm_num), h]
  norm_num

theorem new_bound :
    (75882437858541:ℝ) / 100000000000000 < 2 * lambda3 := by
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (prob_le_lambda3 rule24_borel)
    (show (0:ℝ) ≤ 2 by norm_num))
  rw [real_probability]
  norm_num

theorem compare_to_published :
    (1:ℝ) - 94835 / 393216 < 2 * prob rule24 := by
  rw [real_probability]
  norm_num

end
end NestedCut
#print axioms NestedCut.new_bound
#print axioms NestedCut.real_probability
#print axioms NestedCut.compare_to_published
