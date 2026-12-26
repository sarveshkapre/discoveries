module

public import Mathlib.Tactic

@[expose] public section

namespace ReducedEuler

def delta (F : ℤ → ℤ → ℤ) (a b : ℤ) : ℤ :=
  F a b - F a (-b) + F a (a-b) - F a (a+b) +
    F (b-a) b - F (a+b) b

def parityWeight (a b : ℤ) : ℤ := if (a+b)%2 = 1 then a*b else 0

def degreeTen (u v w a b : ℤ) : ℤ :=
  u*(a^9*b+a*b^9) + v*(a^7*b^3+a^3*b^7) + w*a^5*b^5

/-- The divisor difference on xy gives minus twice the product. -/
theorem square_profile (a b : ℤ) :
    delta (fun x y => x*y) a b = -2*a*b := by
  sorry

/-- The degree-six profile gives 36 times the cube of the product. -/
theorem fourth_profile (a b : ℤ) :
    delta (fun x y => 2*x^3*y^3 - x^5*y - x*y^5) a b = 36*a^3*b^3 := by
  sorry

/-- The parity-weighted difference vanishes unless both indices are odd. -/
theorem odd_profile (a b : ℤ) :
    delta parityWeight a b =
    if a%2 = 1 ∧ b%2 = 1 then -4*a*b else 0 := by
  sorry

/-- A three-point functional annihilates every image of the specified degree-ten family. -/
theorem annihilator (u v w : ℤ) :
    1657425 * delta (degreeTen u v w) 1 1 -
    50688 * delta (degreeTen u v w) 1 2 +
    1237 * delta (degreeTen u v w) 1 3 = 0 := by
  sorry

/-- Only the zero multiple of the target monomial is attainable in this family. -/
theorem sixth_obstruction (u v w c : ℤ)
    (h : ∀ a b : ℤ, delta (degreeTen u v w) a b = c*a^5*b^5) : c = 0 := by
  sorry

end ReducedEuler
