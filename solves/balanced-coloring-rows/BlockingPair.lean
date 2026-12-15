import FractionalPrice

/-! The single-vertex test and two-list product test used at a missing
    within-row pair. All sizes are scaled by the number of colors. -/
namespace BlockingPair
open FractionalPrice

theorem one (a c b d : ℝ) (lo : -(73/1000) ≤ d) (a_le : a ≤ b)
    (block : 7*a*b ≤ 1) (sc : paid d (1+d-b) ≤ c) (under : c < a) :
    a < 3/10 := by
  by_contra! h
  exact under.not_ge ((single a b d lo h a_le block).trans sc)

theorem large_product (x y u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (a : 56/100 ≤ x+u) (b : 56/100 ≤ y+v) (low : u+v ≤ 3/10) :
    1 < 7*x*y := by
  have xy : (56/100-u)*(56/100-v) ≤ x*y :=
    mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  nlinarith [mul_nonneg hu hv]

theorem pair (a c b e x y u v : ℝ)
    (hp : 0 < a) (hq : 0 < b) (pc : 0 ≤ c) (pe : 0 ≤ e)
    (hc : c < a → a < 3/10) (he : e < b → b < 3/10)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ux : 56/100 ≤ x+u) (vy : 56/100 ≤ y+v)
    (mass : u+v ≤ c+e) (block : 7*x*y ≤ 1) :
    1 ≤ c/a+e/b := by
  have ca : 0 ≤ c/a := div_nonneg pc hp.le
  have eb : 0 ≤ e/b := div_nonneg pe hq.le
  by_contra! h
  have ac := hc ((div_lt_one hp).mp (by linarith))
  have be := he ((div_lt_one hq).mp (by linarith))
  have t : c+e < 3/10 := by
    have f : (c/a)*a=c := div_mul_cancel₀ _ hp.ne'
    have g : (e/b)*b=e := div_mul_cancel₀ _ hq.ne'
    nlinarith [mul_le_mul_of_nonneg_left ac.le ca,mul_le_mul_of_nonneg_left be.le eb]
  exact block.not_gt (large_product x y u v hu hv ux vy (by linarith))

#print axioms one
#print axioms large_product
#print axioms pair
end BlockingPair
