import Supremum

namespace NestedCut.Unequal.Sharp
open Finset Filter Topology
noncomputable section
set_option maxHeartbeats 2400000

def pc (c : ℝ) := 512*c^3+768*c^2+168*c-125
def pu (u : ℝ) :=
  -1+18*u-135*u^2+588*u^3-1791*u^4+4050*u^5-6573*u^6+7848*u^7-5940*u^8+1720*u^9
def pv {R : Type} [CommRing R] (x y : R) :=
  46656*y^9 - 2099520*x*y^8 + 38596176*x^2*y^7 - 379130544*x^3*y^6 +
  2187771768*x^4*y^5 - 7721550504*x^5*y^4 + 16898172777*x^6*y^3 -
  22391131752*x^7*y^2 + 16444339200*x^8*y - 5088448000*x^9

variable {r c u : ℝ}
lemma expand_pc (d x : ℝ) :
    d^3*pc x = 512*(x*d)^3+768*(x*d)^2*d+168*(x*d)*d^2-125*d^3 := by unfold pc; ring

lemma eliminate_r (o : Opt r c) : pc c = 0 := by
  let d := 4*(1+r)^2*(1+r^2)
  have rp : 0 < r := by linarith [o.r0]
  have e : c*d=(1+r)^2+4*r^2 := by
    have h := o.value
    unfold ident at h
    unfold d
    linarith only [h]
  apply mul_left_cancel₀ (show d^3 ≠ 0 by unfold d; positivity)
  rw [expand_pc,e]
  have g := o.root
  unfold poly at g
  unfold d
  linear_combination (576+4032*r+4608*r^2-3072*r^3-21120*r^4-32640*r^5-32768*r^6-
    19968*r^7-8640*r^8-1600*r^9)*g

lemma eliminate_c (o : Opt r c) (h : Top c u) : pu u = 0 := by
  have e : c*(16*u^3) = 8*u^3-9*u^2+6*u-1 := by
    have s := h.root
    unfold slope at s
    linarith only [s]
  have v := expand_pc (16*u^3) c
  rw [e,eliminate_r o] at v
  unfold pu
  linear_combination (-1/512)*v

lemma eliminate (o : Opt r c) (h : Top c u) : pv (16*rate c u-12) 1 = 0 := by
  have e : 16*rate c u-12 = u*(1-u)^2 := by
    have s := h.root
    unfold slope at s
    unfold rate
    linear_combination (-u/3)*s
  rw [e]
  have y := eliminate_c o h
  unfold pu at y
  unfold pv
  linear_combination (-46656+1259712*u-13821840*u^2+89326800*u^3-396029736*u^4+
    1305071352*u^5-3349618353*u^6+6888913218*u^7-11546476047*u^8+15908369572*u^9-
    18048634839*u^10+16784739450*u^11-12652570317*u^12+7588105272*u^13-
    3520798524*u^14+1212652560*u^15-290517840*u^16+43034400*u^17-2958400*u^18)*y

end
end NestedCut.Unequal.Sharp
