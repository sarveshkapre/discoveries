import Near

namespace NestedCut.Unequal.Sharp
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 2400000

def aa (c u z : ℝ) := 3-6*u-3*z+(2-4*c)*(z^2+2*u*z+3*u^2)
def bb (c u z : ℝ) := 3-3*(z+u)+(5-16*c)*(z^2+u*z+u^2)
def dd (c z d : ℝ) := 4-c*(24*z^2-16*z*d+4*d^2)
def pocket (c u z d : ℝ) :=
    aa c u z*(z-u)^2 - bb c u z*(z-u)*d + dd c z d*d^2

variable {r c u z d a b : ℝ}
lemma box (o : Opt r c) (h : Top c u) (la : -6/100 ≤ a) (lb : 6/100 ≤ b)
    (ub : b ≤ 8/10) (az : a ≤ z) (zb : z ≤ b) (hd : |d| ≤ 6/100) :
    3-6*(255/1000)-3*b+(84/100)*(b^2+2*(254/1000)*b+3*(254/1000)^2) ≤ aa c u z ∧
    0 ≤ bb c u z ∧
    bb c u z ≤ 3-3*(a+254/1000)+(44/100)*(a^2+(255/1000)*a+(255/1000)^2)+1/1000 ∧
    4-(289/1000)*(24*b^2+16*b*(6/100)+4*(6/100)^2) ≤ dd c z d := by
  have hu := h.u0
  have hv := h.u1
  have hc := o.c0
  have he := o.c1
  have g : 0 ≤ z^2+2*u*z+3*u^2 := by nlinarith [sq_nonneg (z+u)]
  have k : 0 ≤ z^2+u*z+u^2 := by nlinarith [sq_nonneg (z+u)]
  have hu2 := pow_le_pow_left₀ (by norm_num) hu 2
  have hv2 := pow_le_pow_left₀ (by linarith) hv 2
  refine ⟨?_,?_,?_,?_⟩
  · unfold aa
    linarith only [hv,hu2,mul_nonneg (show 0 ≤ 2-4*c-84/100 by linarith) g,
      mul_nonneg (show 0 ≤ b-z by linarith)
        (show 0 ≤ 3-84/100*(b+z+2*u) by linarith),
      mul_nonneg (show 0 ≤ b by linarith) (sub_nonneg.mpr hu)]
  · unfold bb
    linarith only [mul_nonneg (show 0 ≤ 5-16*c-37/100 by linarith) k,
      mul_nonneg (show 0 ≤ 8/10-z by linarith)
        (show 0 ≤ 3-37/100*(8/10+z+u) by linarith), hu2,hu,hv]
  · unfold bb
    linarith only [hu,hv,hv2,mul_nonneg (show 0 ≤ 44/100-(5-16*c) by linarith) k,
      mul_nonneg (show 0 ≤ z-a by linarith)
        (show 0 ≤ 3-44/100*(a+z+u) by linarith),
      mul_nonneg (show 0 ≤ a+6/100 by linarith) (sub_nonneg.mpr hv)]
  · unfold dd
    have hz : |z| ≤ b := abs_le.mpr ⟨by linarith,zb⟩
    have yz := pow_le_pow_left₀ (abs_nonneg _) hz 2
    have yd := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at yz yd
    have e := mul_le_mul hz hd (abs_nonneg _) (by linarith)
    rw [← abs_mul] at e
    have p := (abs_le.mp e).1
    linarith only [yz,yd,p,mul_nonneg (sub_nonneg.mpr he)
      (show 0 ≤ 24*z^2-16*z*d+4*d^2 by nlinarith [sq_nonneg (2*z-d)])]

end
end NestedCut.Unequal.Sharp
