import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conversion of exact objectives to directed decimal bounds.
Feasibility of each objective is checked separately with Arb. -/
namespace LatticeBound
open Real

noncomputable def density (x : ℝ) : ℝ := π^2 / 32 * √x

theorem enclosure (x a b : ℝ) (hx : 0 < x) (hb : 0 < b)
    (l : a^2 * 1024 < 3.14159265358979323846^4 * x)
    (u : 3.14159265358979323847^4 * x < b^2 * 1024) :
    a < density x ∧ density x < b := by
  have idn : density x ^ 2 * 1024 = π^4 * x := by
    unfold density
    rw [mul_pow, Real.sq_sqrt hx.le]
    ring
  have hl : a^2 * 1024 < density x ^ 2 * 1024 := by
    rw [idn]
    apply l.trans
    gcongr
    exact Real.pi_gt_d20
  have hu : density x ^ 2 * 1024 < b^2 * 1024 := by
    rw [idn]
    apply lt_trans _ u
    gcongr
    exact Real.pi_lt_d20
  have hn : 0 ≤ density x := by unfold density; positivity
  constructor
  · by_contra! t
    nlinarith [sq_le_sq₀ hn (hn.trans t) |>.mpr t]
  · by_contra! t
    nlinarith [sq_le_sq₀ hb.le hn |>.mpr t]

theorem ordinary :
    0.616858174837932626 < density 4.000102453652066980315475 ∧
    density 4.000102453652066980315475 < 0.616858174837932627 := by
  apply enclosure <;> norm_num

theorem stronger :
    0.616858081527364794 < density 4.000101243481501580246007584 ∧
    density 4.000101243481501580246007584 < 0.616858081527364795 := by
  apply enclosure <;> norm_num

theorem old_ordinary :
    0.616858174941865402 < density 4.000102455 ∧
    density 4.000102455 < 0.616858174941865403 := by
  apply enclosure <;> norm_num

theorem old_stronger :
    0.616858081527507516 < density 4.00010124348335258054 ∧
    density 4.00010124348335258054 < 0.616858081527507517 := by
  apply enclosure <;> norm_num

theorem benchmarks :
    0.616850275068084913 < π^2/16 ∧ π^2/16 < 0.616850275068084914 := by
  have h : density 4 = π^2/16 := by
    have r : √(4:ℝ) = 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [density,r]
    ring
  rw [← h]
  apply enclosure <;> norm_num

theorem final_comparison :
    π^2/16 < density 4.000101243481501580246007584 ∧
    density 4.000101243481501580246007584 < 0.616858081527365 ∧
    (0.616858081527365:ℝ) < density 4.00010124348335258054 ∧
    density 4.00010124348335258054 < density 4.000102453652066980315475 ∧
    density 4.000102453652066980315475 < 0.616858174837933 ∧
    (0.616858174837933:ℝ) < density 4.000102455 := by
  have ⟨a,b⟩ := ordinary
  have ⟨c,d⟩ := stronger
  have ⟨e,f⟩ := old_stronger
  have g := old_ordinary.1
  have h := benchmarks.2
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

#print axioms final_comparison
end LatticeBound
