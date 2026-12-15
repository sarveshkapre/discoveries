import Pinned
namespace Ternary.Quad.Radii.Walsh
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000


theorem obstruction (w : J → Color) (hw : Refines (test w) x)
    (hg : ∀ i, 0 < i → i ≤ 146 → |massAt v (test w) i 0 - center (a i 0)| < (i:ℚ)) : False := by
  have hbin (j : G) : w (some j) = 0 ∨ w (some j) = 1 := by
    have h : test w (some j) 2 = 0 := hw _ _ rfl
    revert h
    unfold test
    generalize w (some j) = z
    fin_cases z <;> decide
  have pair (j : G) : test w (some j) 0 + test w (some j) 1 = 1 := by
    rcases hbin j with e|e <;> norm_num [test,e]
  have bound (b : Bool) (r : G) : sgn b * coeff (imbalance (test w)) r ≤ 8 := by
    have lo : 18 < pos b r := by unfold pos; omega
    have hi : pos b r ≤ 146 := by unfold pos; omega
    have g := (abs_lt.mp (hg (pos b r) (by omega) hi)).2
    rw [count_id] at g
    have he : center (a (pos b r) 0) = 32 - ((pos b r : ℚ) - 4) + 1/3 := by
      simp [a,center,gap,not_le.mpr lo]
    rw [he] at g
    have lt : (countAt v w (pos b r) 0 : ℚ) < 37 := by linarith
    have cap : countAt v w (pos b r) 0 ≤ 36 := by
      have : countAt v w (pos b r) 0 < 37 := by exact_mod_cast lt
      omega
    have le : (countAt v w (pos b r) 0 : ℚ) ≤ 36 := by exact_mod_cast cap
    have e := identity (test w) 1 pair (pos b r)
    rw [count_id,decode] at e
    change 2 * _ = _ + _ + sgn b * coeff (imbalance (test w)) r at e
    linarith [(test_valid w).nonneg none (query v (pos b r) 0 none)]
  apply spike (imbalance (test w))
  · intro j
    rcases hbin j with e|e <;> norm_num [imbalance,test,e]
  · have g := abs_lt.mp (hg 1 (by decide) (by decide))
    have e := identity (test w) 1 pair 1
    rw [show pick 1 = (false,W.e) by simp [pick]] at e
    change 2 * _ = _ + _ + 1 * coeff (imbalance (test w)) W.e at e
    norm_num [a,center,gap] at g
    have t := (test_valid w).nonneg none (query v 1 0 none)
    have l := (test_valid w).le none (query v 1 0 none)
    rw [abs_lt]
    constructor <;> linarith
  · intro r
    have h := bound true r
    have g := bound false r
    norm_num [sgn] at h g
    exact abs_le.mpr ⟨by linarith,g⟩

/-- This refutes the auxiliary rounding condition only. -/
theorem no_free : ¬ FreeCore := by
  intro core
  obtain ⟨w,hw,hg⟩ := core J (by rw [card]; decide) v x a ok sizes.2.1 sizes.1
    sizes.2.2 (fun i _ _ => centered i) start_exact within pinned
  exact obstruction w hw (fun i lo hi => hg i lo (by omega) 0)

#print axioms obstruction
#print axioms no_free

end
end Ternary.Quad.Radii.Walsh
