/- Formalization of the common-root reduction attributed to maxkieff.
The normalized uniform moments are Aargau's. See CREDITS.md. -/
import CommonDescent
open PEqualNP.Outside.L_gct_234.SparseCubes

namespace BinomialOrder
noncomputable section

set_option maxHeartbeats 4000000 in
private theorem two_widths (p x y u v w : ℝ)
    (hp : p ≠ 0) (hq : 1-p ≠ 0) (hxy : x ≠ y)
    (h1 : p*x + (1-p)*y = 0)
    (h2 : p*(x^2+u) + (1-p)*(y^2+v) = w)
    (h3 : p*(x^3+3*x*u) + (1-p)*(y^3+3*y*v) = 0)
    (h4 : p*(x^4+6*x^2*u+13*u^2/5)+(1-p)*(y^4+6*y^2*v+13*v^2/5) = 13*w^2/5) :
    9*u = 8*(-y)^2+5*(-y)*x+5*x^2 ∧
    9*v = 8*x^2+5*x*(-y)+5*(-y)^2 := by
  let d := x-y
  have hd : d ≠ 0 := sub_ne_zero.mpr hxy
  have ex : x=(1-p)*d := by dsimp [d]; linear_combination h1
  have ey : y=(-p)*d := by dsimp [d]; linear_combination h1
  let U := u/d^2
  let V := v/d^2
  let W := w/d^2
  have eu : u = U*d^2 := (div_mul_cancel₀ _ (pow_ne_zero 2 hd)).symm
  have ev : v = V*d^2 := (div_mul_cancel₀ _ (pow_ne_zero 2 hd)).symm
  have ew : w = W*d^2 := (div_mul_cancel₀ _ (pow_ne_zero 2 hd)).symm
  rw [ex,ey,eu,ev,ew] at h2 h4
  rw [ex,ey,eu,ev] at h3
  obtain ⟨l,r⟩ := width_pair p U V W hp hq
    (by apply mul_left_cancel₀ (pow_ne_zero 2 hd); linear_combination h2)
    (by apply mul_left_cancel₀ (pow_ne_zero 3 hd); linear_combination h3)
    (by apply mul_left_cancel₀ (pow_ne_zero 4 hd); linear_combination h4)
  rw [ex,ey,eu,ev]
  constructor
  · linear_combination d^2*l
  · linear_combination d^2*r

def centerSum (a : Arm) : ℤ := (a.left:ℤ) + a.right
def separation (a : Arm) : ℤ := (a.left:ℤ) - a.right

private theorem cast_width (a b c : Arm)
    (h : 9*a.vanVariance = 8*(c.vanMean-b.vanMean)^2 +
      5*(c.vanMean-b.vanMean)*(a.vanMean-c.vanMean) + 5*(a.vanMean-c.vanMean)^2) :
    separation a ^ 2 = 8*(centerSum c-centerSum b)^2 +
      5*(centerSum c-centerSum b)*(centerSum a-centerSum c) + 5*(centerSum a-centerSum c)^2 := by
  have e : (separation a : ℝ)^2 = 8*((centerSum c:ℝ)-centerSum b)^2 +
      5*((centerSum c:ℝ)-centerSum b)*((centerSum a:ℝ)-centerSum c) +
      5*((centerSum a:ℝ)-centerSum c)^2 := by
    dsimp [centerSum,separation]
    push_cast
    unfold Arm.vanMean Arm.vanVariance at h
    linear_combination (4:ℝ)/9 * h
  exact_mod_cast e

set_option maxHeartbeats 4000000 in
theorem common_mixture (p : ℝ) (a b c : Arm)
    (hp : p ≠ 0) (hq : 1-p ≠ 0)
    (h : ∀ n : ℕ, n ≤ 4 →
      p*uniformCubeMoment n (a.vanMean-c.vanMean) a.vanVariance +
      (1-p)*uniformCubeMoment n (b.vanMean-c.vanMean) b.vanVariance =
      uniformCubeMoment n 0 c.vanVariance) :
    a.vanMean=c.vanMean ∧ b.vanMean=c.vanMean ∧
    a.vanVariance=c.vanVariance ∧ b.vanVariance=c.vanVariance := by
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  norm_num [uniformCubeMoment] at h1 h2 h3 h4
  have eq : a.vanMean = b.vanMean := by
    by_contra he
    obtain ⟨l,r⟩ := two_widths p _ _ _ _ _ hp hq
      (sub_left_inj.ne.mpr he) h1 h2 h3 h4
    rw [neg_sub] at l r
    have u := cast_width a b c l
    have v := cast_width b a c (by linear_combination r)
    have v' : separation b ^ 2 = 8*(centerSum a-centerSum c)^2 +
        5*(centerSum a-centerSum c)*(centerSum c-centerSum b) +
        5*(centerSum c-centerSum b)^2 := by linear_combination v
    obtain ⟨f,g⟩ := maxkieff_descent _ _ _ _ u v'
    have same : centerSum a = centerSum b :=
      (sub_eq_zero.mp g).trans (sub_eq_zero.mp f)
    have same' := congrArg (Int.cast : ℤ → ℝ) same
    dsimp [centerSum] at same'
    push_cast at same'
    exact he (by unfold Arm.vanMean; rw [same'])
  rw [eq] at h1
  have ec : b.vanMean=c.vanMean := by linear_combination h1
  rw [eq,ec] at h2 h4
  norm_num at h2 h4
  have vw : c.vanVariance = p*a.vanVariance+(1-p)*b.vanVariance :=
    by linear_combination -h2
  rw [vw] at h4
  have sq : p*(1-p)*(a.vanVariance-b.vanVariance)^2=0 :=
    by linear_combination (5:ℝ)/13*h4
  have uv : a.vanVariance=b.vanVariance :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp sq).resolve_left (mul_ne_zero hp hq)))
  rw [uv] at vw
  exact ⟨eq.trans ec,ec,by rw [uv,vw];ring,by rw [vw];ring⟩

#print axioms maxkieff_descent
#print axioms common_mixture
end
end BinomialOrder
