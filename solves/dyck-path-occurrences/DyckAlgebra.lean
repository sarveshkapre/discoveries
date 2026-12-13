import Mathlib

/-! Algebraic identities for A243366, independent of the coefficient asymptotics. -/

namespace DyckAlgebra

def cubic {R : Type*} [CommRing R] (x t f : R) : R :=
  (t - 1) * x ^ 3 * f ^ 3 +
    (-x - (t - 1) * (x ^ 2 + x ^ 3)) * f ^ 2 +
    (1 + (t - 1) * (x ^ 2 + x ^ 3)) * f - 1

/-- The forest, leaf-boundary forest and qualifying tree equations imply the cubic. -/
theorem cubic_of_forests {R : Type*} [CommRing R] {x t f l g : R}
    (forest : f = 1 + x * l + x * (f - 1) * f)
    (leafBoundary : l = f + (t - 1) * g * f)
    (good : g = x ^ 2 * (l - 1)) : cubic x t f = 0 := by
  have h₁ : f - 1 - x * f ^ 2 = x * (t - 1) * g * f := by
    linear_combination forest + x * leafBoundary
  have h₂ : g * (1 - (t - 1) * x ^ 2 * f) = x ^ 2 * (f - 1) := by
    linear_combination good + x ^ 2 * leafBoundary
  unfold cubic
  linear_combination (1 - (t - 1) * x ^ 2 * f) * h₁ + x * (t - 1) * f * h₂

def discriminant {R : Type*} [CommRing R] (a b c d : R) : R :=
  b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d

def reciprocalPolynomial {R : Type*} [CommRing R] (x : R) : R :=
  1 - 2*x - 10*x^2 + 12*x^3 - 5*x^4 - 2*x^5 - 5*x^6 - 8*x^7 - 3*x^8

theorem avoidance_discriminant {R : Type*} [CommRing R] (x : R) :
    discriminant (-(x^3)) (-x + x^2 + x^3) (1 - x^2 - x^3) (-1) =
      x^2 * (1 + x^2) * reciprocalPolynomial x := by
  unfold discriminant reciprocalPolynomial
  ring

def growthPolynomial {R : Type*} [CommRing R] (d : R) : R :=
  d^8 - 2*d^7 - 10*d^6 + 12*d^5 - 5*d^4 - 2*d^3 - 5*d^2 - 8*d - 3

theorem reciprocals {R : Type*} [Field R] {x : R} (hx : x ≠ 0) :
    x^8 * growthPolynomial x⁻¹ = reciprocalPolynomial x := by
  unfold growthPolynomial reciprocalPolynomial
  field_simp

theorem discrim_signs :
    0 < reciprocalPolynomial (257 / 1000 : ℝ) ∧
    reciprocalPolynomial (129 / 500 : ℝ) < 0 := by
  norm_num [reciprocalPolynomial]

theorem growth_signs :
    growthPolynomial (97 / 25 : ℝ) < 0 ∧
    0 < growthPolynomial (389 / 100 : ℝ) := by
  norm_num [growthPolynomial]

end DyckAlgebra

#print axioms DyckAlgebra.cubic_of_forests
#print axioms DyckAlgebra.avoidance_discriminant
#print axioms DyckAlgebra.reciprocals

#print axioms DyckAlgebra.discrim_signs
#print axioms DyckAlgebra.growth_signs
