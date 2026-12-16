import Parameters

namespace NestedCut.Unequal.Sharp
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 2400000

variable {r c u : ℝ}
def H (c t z : ℝ) := 4*c*(t+z)^2*(t^2+z^2)-(t+z)^2*t^2-4*t^2*z^2
def deriv (r c : ℝ) := 16*c*r^3+24*c*r^2+(16*c-10)*r+8*c-2
lemma stationary (o : Opt r c) : deriv r c = 0 := by
  have rp : 0 < r := by linarith [o.r0]
  apply mul_left_cancel₀ (show (1+r)*(1+r^2) ≠ 0 by positivity)
  have a := o.value
  have b := o.root
  unfold ident at a
  unfold poly at b
  unfold deriv
  linear_combination (2*(1+r^2)+2*r*(1+r))*a + 2*r*b

lemma H_id (o : Opt r c) (t z : ℝ) :
    H c t z = (z-r*t)^2 *
      (4*c*z^2 + (8*c+8*c*r)*z*t + (12*c*r^2+16*c*r+8*c-5)*t^2) := by
  have a := o.value
  have d := stationary o
  unfold ident at a
  unfold deriv at d
  unfold H
  linear_combination t^4*a + t^3*(z-r*t)*d

lemma H_pos (o : Opt r c) {t z : ℝ} (ht : 0 ≤ t) (hz : 0 ≤ z) : 0 ≤ H c t z := by
  have rp : 0 < r := by linarith [o.r0]
  have cp : 0 < c := by linarith [o.c0]
  have l : 0 ≤ 12*c*r^2+16*c*r+8*c-5 := by
    linarith only [o.c0,mul_le_mul o.c0 o.r0 (by norm_num) cp.le,
      mul_le_mul o.c0 (pow_le_pow_left₀ (by norm_num) o.r0 2) (by norm_num) cp.le]
  rw [H_id o]
  positivity

def base (n k t : ℝ) :=
  12*t*n^2*k - 6*t^2*n^2 - 18*k*t^2*n + 12*t^3*n + 10*k*t^3 - 8*t^4

def low (c n k : ℝ) := 2*k*n^3 + c*k^4

def high (c n k : ℝ) := 6*(k-n)*n^3 + low c n (2*n-k)

lemma core_id (c n k t : ℝ) :
    k^2*(low c n k - base n k t - c*(2*t-k)^4) =
    2 * ((k*(n-t)-2*t*(k-t))^2 * (k*(n-t)+t*(k-t)) + t*(k-t)*H c t (k-t)) := by
  unfold low base H
  ring

lemma core (o : Opt r c) {n k t : ℝ} (ht : 0 ≤ t) (htk : t ≤ k) (hkn : k ≤ n) :
    base n k t + c*(2*t-k)^4 ≤ low c n k := by
  rcases (ht.trans htk).eq_or_lt with h|h
  · have e : t = 0 := by linarith
    rw [e,←h]
    simp [base,low]
  have b := H_pos o ht (sub_nonneg.mpr htk)
  have l : 0 ≤ k*(n-t)+t*(k-t) := by
    have a : 0 ≤ n-t := by linarith
    have d : 0 ≤ k-t := by linarith
    positivity
  have a : 0 ≤ t*(k-t)*H c t (k-t) :=
    mul_nonneg (mul_nonneg ht (sub_nonneg.mpr htk)) b
  have g : 0 ≤ k^2*(low c n k - base n k t - c*(2*t-k)^4) := by
    rw [core_id]
    positivity
  linarith [nonneg_of_mul_nonneg_right g (by positivity : 0 < k^2)]

lemma top_id (h : Top c u) (n t : ℝ) :
    4*(3*rate c u*n^4 - base n n t - c*(2*t-n)^4) =
      ((2*t-n)-u*n)^2 *
      ((3-6*u)*n^2-3*(2*t-n)*n+
        (2-4*c)*((2*t-n)^2+2*u*n*(2*t-n)+3*u^2*n^2)) := by
  have e := h.root
  unfold slope at e
  unfold base rate
  linear_combination ((2*t-n)-u*n)*n^3*e

end
end NestedCut.Unequal.Sharp
