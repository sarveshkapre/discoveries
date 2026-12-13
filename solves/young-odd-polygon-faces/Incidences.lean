import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/- Algebraic parts of the nonconcurrence test. The sparse-relation lemma
and geometry are proved on paper. The two case traversals are Python. -/
namespace Dissection

variable {R : Type} [CommRing R]

/-- After scaling two columns, the coefficients through the point (x,X)
and the point (s*y/2,s*Y/2) have the following form. Capital letters
will be inverses in the application, but the polynomial identities
hold even for formal coordinates. -/
def lineX (s X Y : R) := 2*X - s*Y
def lineY (s x y : R) := s*y - 2*x
def lineZ (x X y Y : R) := x*Y - X*y

theorem on_vertex (s x X y Y : R) :
    lineX s X Y * x + lineY s x y * X + s * lineZ x X y Y = 0 := by
  unfold lineX lineY lineZ
  ring

theorem on_midpoint (s x X y Y : R) :
    lineX s X Y * (s*y) + lineY s x y * (s*Y) + 2*s * lineZ x X y Y = 0 := by
  unfold lineX lineY lineZ
  ring

/-- The two-by-two minor in a cyclic expansion along the third column. -/
theorem minor_expansion (s x X y Y z Z w W : R) :
    lineX s X Y * lineY s z w - lineX s Z W * lineY s x y =
      4 * (x*Z - X*z) - 2*s * ((x*W - X*w) + (y*Z - Y*z)) +
      s^2 * (y*W - Y*w) := by
  unfold lineX lineY
  ring

theorem concurrent (a b c d e f g h i x y z : R)
    (first : a*x+b*y+c*z = 0) (second : d*x+e*y+f*z = 0)
    (third : g*x+h*y+i*z = 0) (unitZ : IsUnit z) :
    c*(d*h-g*e)+f*(g*b-a*h)+i*(a*e-d*b) = 0 := by
  have E : (c*(d*h-g*e)+f*(g*b-a*h)+i*(a*e-d*b))*z =
      (a*x+b*y+c*z)*(d*h-g*e)+(d*x+e*y+f*z)*(g*b-a*h)+
      (g*x+h*y+i*z)*(a*e-d*b) := by ring
  rw [first, second, third, zero_mul, zero_mul, zero_mul, add_zero, add_zero] at E
  exact unitZ.mul_left_inj.mp (E.trans (zero_mul z).symm)

theorem symmetric_expansion (x X y Y : R) :
    (x-X)*(y-Y) = (x*y + X*Y) - (x*Y + X*y) := by ring

/-- The successive divisibilities in the integral group ring. -/
theorem lift_twice (s a b c u v : R)
    (hc : c = 2*u) (hb : b - s*u = 2*v) :
    4*a - 2*s*b + s^2*c = 4*(a - s*v) := by
  have b' : b = 2*v + s*u := (sub_eq_iff_eq_add.mp hb)
  rw [b',hc]
  ring

/-- If the pivot is a unit and a relation is satisfied, then the variables
other than its pivot can be reparameterized with no loss of solutions.
This statement works over a residue ring of composite order. -/
theorem pivot_cover {I : Type} (indices : Finset I) (a e x : I → R)
    (p : Rˣ) (b t : R)
    (relation : (p : R) * t + ∑ i ∈ indices, e i * x i = 0) :
    b*t + ∑ i ∈ indices, a i * x i =
      ∑ i ∈ indices, ((p : R) * a i - b * e i) * ((↑p⁻¹ : R) * x i) := by
  let y : I → R := fun i => (↑p⁻¹ : R) * x i
  have recover (i : I) : (p : R) * y i = x i := by
    dsimp [y]
    rw [← mul_assoc, Units.mul_inv, one_mul]
  have solve : t = -(∑ i ∈ indices, e i * y i) := by
    apply p.isUnit.mul_right_inj.mp
    rw [mul_neg, Finset.mul_sum]
    have h (i : I) : (p : R) * (e i * y i) = e i * x i := by
      rw [mul_left_comm, recover]
    simp only [h]
    exact eq_neg_of_add_eq_zero_left relation
  have term (i : I) :
      ((p : R) * a i - b * e i) * y i = a i * x i - b * (e i * y i) := by
    rw [sub_mul, mul_assoc, mul_left_comm, recover, mul_assoc]
  change _ = ∑ i ∈ indices, ((p : R) * a i - b * e i) * y i
  simp only [term, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [solve,mul_neg,add_comm,sub_eq_add_neg]

#print axioms on_vertex
#print axioms on_midpoint
#print axioms minor_expansion
#print axioms concurrent
#print axioms symmetric_expansion
#print axioms lift_twice
#print axioms pivot_cover

end Dissection
