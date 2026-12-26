module
-- Lean module port of https://github.com/sarveshkapre/discoveries/blob/09637739d44317d8a3f5797ea71a13477390cbf6/solves/cubic-euler-comparisons/DivisorProfiles.lean

public import Mathlib.Tactic.Ring
public import Mathlib.Data.Int.Basic

@[expose] public section

/- Polynomial calculations in the six-term divisor convolution. -/
namespace ReducedEuler

def delta (F : ℤ → ℤ → ℤ) (a b : ℤ) : ℤ :=
  F a b - F a (-b) + F a (a-b) - F a (a+b) +
    F (b-a) b - F (a+b) b

theorem square_profile (a b : ℤ) :
    delta (fun x y => x*y) a b = -2*a*b := by
  unfold delta
  ring

theorem fourth_profile (a b : ℤ) :
    delta (fun x y => 2*x^3*y^3 - x^5*y - x*y^5) a b = 36*a^3*b^3 := by
  unfold delta
  ring

def parityWeight (a b : ℤ) : ℤ := if (a+b)%2 = 1 then a*b else 0

theorem odd_profile (a b : ℤ) :
    delta parityWeight a b =
    if a%2 = 1 ∧ b%2 = 1 then -4*a*b else 0 := by
  have expand :
      delta parityWeight a b =
      (if (a+b)%2=1 then 2*a*b else 0) -
      (if b%2=1 then 2*a*b else 0) -
      (if a%2=1 then 2*a*b else 0) := by
    unfold delta parityWeight
    have h₁ : (a + -b)%2 = (a+b)%2 := by omega
    have h₂ : (a+(a-b))%2 = b%2 := by omega
    have h₃ : (a+(a+b))%2 = b%2 := by omega
    have h₄ : (b-a+b)%2 = a%2 := by omega
    have h₅ : (a+b+b)%2 = a%2 := by omega
    rw [h₁,h₂,h₃,h₄,h₅]
    split_ifs <;> ring
  rw [expand]
  split_ifs <;> first | omega | ring

/-- All symmetric homogeneous forms of degree ten odd in both variables. -/
def degreeTen (u v w a b : ℤ) : ℤ :=
  u*(a^9*b+a*b^9) + v*(a^7*b^3+a^3*b^7) + w*a^5*b^5

/-- A three-point functional vanishes on the image of the restricted map. -/
theorem annihilator (u v w : ℤ) :
    1657425 * delta (degreeTen u v w) 1 1 -
    50688 * delta (degreeTen u v w) 1 2 +
    1237 * delta (degreeTen u v w) 1 3 = 0 := by
  unfold delta degreeTen
  ring

theorem sixth_obstruction (u v w c : ℤ)
    (h : ∀ a b : ℤ, delta (degreeTen u v w) a b = c*a^5*b^5) : c = 0 := by
  have ha := annihilator u v w
  rw [h 1 1, h 1 2, h 1 3] at ha
  have hp : 336000*c = 0 := by
    calc
      336000*c = 1657425 * (c*1^5*1^5) - 50688 * (c*1^5*2^5)
          + 1237 * (c*1^5*3^5) := by ring
      _ = 0 := ha
  omega

#print axioms square_profile
#print axioms fourth_profile
#print axioms odd_profile
#print axioms annihilator
#print axioms sixth_obstruction

end ReducedEuler
