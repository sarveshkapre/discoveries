import Mathlib

/-! Polynomial bounds for deleting d edges from a clique on m+1 vertices.
    These inequalities are normalized by a common factorial. -/
namespace HamiltonLoss

theorem insertion (p a b : ℤ) (hp : 2 ≤ p) (ha : 1 ≤ a) (hab : a ≤ b) :
    p*(p-1)*(p+a+b-2) ≤ (p+a-1)*(p+a-2)*(p-a+b) := by
  have u : 0 ≤ (p-a+b)*(2*p+a-2)-2*p*(p-1) := by
    have := mul_nonneg (show 0 ≤ b-a by omega) (show 0 ≤ 2*p+a-2 by omega)
    nlinarith [mul_nonneg (show 0 ≤ a by omega) (show 0 ≤ p by omega)]
  nlinarith [mul_nonneg (show 0 ≤ a-1 by omega) u]

theorem residual (t a b : ℤ) (ha : 1 ≤ a) (hb : 0 ≤ b) (hab : b < a)
    (ht : b+2 ≤ t) :
    (b+1)*(t+a-2) ≤ 2*t*(a-1) ∨ b = 0 := by
  by_cases h : b = 0
  · exact Or.inr h
  left
  have h2 : 2 ≤ a := by omega
  by_cases s : a ≤ t
  · nlinarith [mul_nonneg (show 0 ≤ a-b-1 by omega) (show 0 ≤ t+a-2 by omega),
       mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ t-a by omega)]
  · nlinarith [mul_nonneg (show 0 ≤ t-b-1 by omega) (show 0 ≤ t+a-2 by omega),
       mul_nonneg (show 0 ≤ t by omega) (show 0 ≤ a-t by omega)]

theorem star_bound (t a b : ℤ) (ha : 1 ≤ a) (hb : 0 ≤ b) (hab : b < a)
    (ht : b+2 ≤ t) :
    (t-b)*(t-b-1)*(t+a-2) ≤ t*(t-1)*(t+a-2-2*b) := by
  rcases residual t a b ha hb hab ht with h|h
  · nlinarith [mul_le_mul_of_nonneg_left h hb]
  · subst b
    simp

theorem leaf_count (m d : ℤ) (hd : 0 ≤ d) (hm : d + 2 ≤ m) :
    (m-d)*(m-d-1) ≤ m*(m-1) := by
  nlinarith [mul_nonneg hd (show 0 ≤ 2*m-d-1 by omega)]

#print axioms insertion
#print axioms residual
#print axioms star_bound
#print axioms leaf_count
end HamiltonLoss
