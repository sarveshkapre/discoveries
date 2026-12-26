module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Arithmetic for the two-point counterexample and the large-modulus
collinearity argument in AICR 0074. -/
public section
namespace LineFitting

/-- Number of points in {(0,1), (2,2)} hit by a signed integer line. -/
def integerHits (a b : ℤ) : ℕ :=
  (if b = 1 then 1 else 0) + (if 2 * a + b = 2 then 1 else 0)

/-- Number of hits after reduction modulo p. -/
def modularHits (p a b : ℤ) : ℕ :=
  (if b ≡ 1 [ZMOD p] then 1 else 0) +
    (if 2 * a + b ≡ 2 [ZMOD p] then 1 else 0)

/-- The best integer fit gets one point. An explicit modular line gets both
for every odd modulus at least three, in particular for every odd prime. -/
theorem two_point_gap (p : ℤ) (hp : Odd p) (_ : 3 ≤ p) :
    (∀ a b, integerHits a b ≤ 1) ∧ integerHits 0 1 = 1 ∧
    ∃ a b, modularHits p a b = 2 := by
  constructor
  · intro a b
    unfold integerHits
    split <;> split <;> omega
  constructor
  · decide
  · obtain ⟨k, hk⟩ := hp
    refine ⟨k + 1, 1, ?_⟩
    have h : 2 * (k + 1) + 1 ≡ 2 [ZMOD p] := by
      apply Int.modEq_iff_dvd.mpr
      exact ⟨-1, by omega⟩
    simp [modularHits, h]

/-- Two distinct points on y = n − x cannot both lie on an integer line
with nonnegative slope. The modular line of slope −1 hits them all. -/
theorem decreasing_unique (a b n x z : ℤ) (ha : 0 ≤ a)
    (hx : a*x + b = n-x) (hz : a*z + b = n-z) : x = z := by
  have h : (a+1)*(x-z) = 0 := by linarith
  rcases mul_eq_zero.mp h with h | h <;> omega

/-- Twice the signed area of the triangle, up to an overall sign. -/
@[expose] def det {R : Type*} [CommRing R] (x₁ x₂ x₃ y₁ y₂ y₃ : R) : R :=
  (x₂-x₁)*y₃ + (x₃-x₂)*y₁ - (x₃-x₁)*y₂

theorem determinant_bound {n x₁ x₂ x₃ y₁ y₂ y₃ : ℤ}
    (hx₁ : 0 ≤ x₁) (hx₂ : x₁ ≤ x₂) (hx₃ : x₂ ≤ x₃) (hxn : x₃ ≤ n)
    (hy₁ : 0 ≤ y₁ ∧ y₁ ≤ n) (hy₂ : 0 ≤ y₂ ∧ y₂ ≤ n)
    (hy₃ : 0 ≤ y₃ ∧ y₃ ≤ n) : |det x₁ x₂ x₃ y₁ y₂ y₃| ≤ n^2 := by
  have h₁ : 0 ≤ (x₂-x₁)*y₃ + (x₃-x₂)*y₁ :=
    add_nonneg (mul_nonneg (by omega) hy₃.1) (mul_nonneg (by omega) hy₁.1)
  have h₂ : (x₂-x₁)*y₃ + (x₃-x₂)*y₁ ≤ (x₃-x₁)*n := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx₂) (sub_nonneg.mpr hy₃.2),
      mul_nonneg (sub_nonneg.mpr hx₃) (sub_nonneg.mpr hy₁.2)]
  have h₃ : 0 ≤ (x₃-x₁)*y₂ := mul_nonneg (by omega) hy₂.1
  have h₄ : (x₃-x₁)*y₂ ≤ (x₃-x₁)*n := mul_le_mul_of_nonneg_left hy₂.2 (by omega)
  have h₅ : (x₃-x₁)*n ≤ n*n := mul_le_mul_of_nonneg_right (by omega) (by omega)
  unfold det
  rw [abs_le, pow_two]
  omega

/-- If three grid points lie on a modular affine line for p > n² then their
integer determinant vanishes. The proof only needs the modulus bound. -/
theorem lift_collinearity {n p a b x₁ x₂ x₃ y₁ y₂ y₃ : ℤ}
    (hp : n^2 < p)
    (hx₁ : 0 ≤ x₁) (hx₂ : x₁ ≤ x₂) (hx₃ : x₂ ≤ x₃) (hxn : x₃ ≤ n)
    (hy₁ : 0 ≤ y₁ ∧ y₁ ≤ n) (hy₂ : 0 ≤ y₂ ∧ y₂ ≤ n)
    (hy₃ : 0 ≤ y₃ ∧ y₃ ≤ n)
    (m₁ : a*x₁+b ≡ y₁ [ZMOD p]) (m₂ : a*x₂+b ≡ y₂ [ZMOD p])
    (m₃ : a*x₃+b ≡ y₃ [ZMOD p]) : det x₁ x₂ x₃ y₁ y₂ y₃ = 0 := by
  have h := ((m₃.mul_left (x₂-x₁)).add (m₁.mul_left (x₃-x₂))).sub (m₂.mul_left (x₃-x₁))
  have hz : (x₂-x₁)*(a*x₃+b)+(x₃-x₂)*(a*x₁+b)-(x₃-x₁)*(a*x₂+b) = 0 := by ring
  rw [hz] at h
  apply Int.eq_zero_of_abs_lt_dvd
  · simpa [det] using h.dvd
  · exact lt_of_le_of_lt (determinant_bound hx₁ hx₂ hx₃ hxn hy₁ hy₂ hy₃) hp

#print axioms two_point_gap
#print axioms decreasing_unique
#print axioms lift_collinearity
end LineFitting
