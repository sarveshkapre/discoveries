module

public import Unequal

@[expose] public section

namespace NestedCut.Unequal

def exampleRule (l a b : ℕ) : Rule := layer l (a+b) (flip (layer a 0 (build [])))

theorem count7 : literal (exampleRule 45 20 15) 128 = 203697440 := by
  have h := two_layers 45 20 15 48
  have e : (3:ℤ) * literal (exampleRule 45 20 15) 128 = 3 * 203697440 :=
    h.trans (by decide +kernel)
  exact mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0) e

theorem count24 : literal (exampleRule 5823223 2734984 1963871) 16777216 =
    60121368059323173915538840208 := by
  have h := two_layers 5823223 2734984 1963871 6255138
  have e : (3:ℤ) * literal (exampleRule 5823223 2734984 1963871) 16777216 =
      3 * 60121368059323173915538840208 := h.trans (by decide +kernel)
  exact mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0) e

noncomputable section
theorem transfer (f : Rule) (q : ℕ) (hq : 0 < q) (n : ℤ)
    (h : literal f q = n) : 2*prob (liftRule f q) = (n:ℝ)/(q:ℝ)^4 := by
  rw [lift_value f hq, ← h, ← directed_twice]
  push_cast
  ring

def rule7 := liftRule (exampleRule 45 20 15) 128

def rule24new := liftRule (exampleRule 5823223 2734984 1963871) 16777216

theorem beyond_centered :
    BorelRule rule7 ∧ 2*prob rule7 = 6365545/8388608 ∧ bestNested < 2*prob rule7 := by
  have p : 2*prob rule7 = 6365545/8388608 := by
    unfold rule7
    rw [transfer _ _ (by decide) _ count7]
    norm_num
  refine ⟨lift_borel _ _,p,?_⟩
  rw [p]
  exact tight_bracket.2.trans (by norm_num)

theorem stronger_bound :
    BorelRule rule24new ∧
    2*prob rule24new = 3757585503707698369721177513/4951760157141521099596496896 ∧
    (75883834928645:ℝ)/10^14 < 2*prob rule24new ∧ 2*prob rule24new ≤ 2*lambda3 := by
  have p : 2*prob rule24new =
      3757585503707698369721177513/4951760157141521099596496896 := by
    unfold rule24new
    rw [transfer _ _ (by decide) _ count24]
    norm_num
  refine ⟨lift_borel _ _, p, ?_, mul_le_mul_of_nonneg_left
    (prob_le_lambda3 (lift_borel _ _)) (by norm_num)⟩
  rw [p]
  norm_num
end
end NestedCut.Unequal
#print axioms NestedCut.Unequal.beyond_centered
#print axioms NestedCut.Unequal.stronger_bound
