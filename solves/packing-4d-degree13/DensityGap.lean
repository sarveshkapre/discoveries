import AxisGap

namespace LatticeBound
open Real

theorem density_gap {ι : Type*} [Fintype ι] (p : ι → Node → ℝ)
    (poisson : (∑ i : Node, weight i * axis p (shell i)) ≤ axis p 0 - 4) :
    π^2/16 + 15/10^21 < density (axis p 0) := by
  have hh := positive_gap p poisson
  have ht : 2 + (49:ℝ)/10^21 < √(axis p 0) := by
    apply (Real.lt_sqrt (show (0:ℝ) ≤ 2 + (49:ℝ)/10^21 by norm_num)).mpr
    linarith
  have hp : (3.14:ℝ)^2 < π^2 := by gcongr; exact pi_gt_d2
  calc
    _ < π^2 / 32 * (2 + (49:ℝ)/10^21) := by linarith
    _ < density (axis p 0) := mul_lt_mul_of_pos_left ht (by positivity)

#print axioms density_gap
end LatticeBound
