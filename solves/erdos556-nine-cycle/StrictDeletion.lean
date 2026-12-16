import Mathlib

/-! Strictness in the clique inequality apart from stars, a triangle,
    and the separate matching argument. -/
namespace StrictDeletion

theorem many (p a b : ℤ) (hp : 2 ≤ p) (ha : 2 ≤ a) (hab : a ≤ b) :
    p*(p-1)*(p+a+b-2) < (p+a-1)*(p+a-2)*(p-a+b) := by
  have u : 0 < (p-a+b)*(2*p+a-2)-2*p*(p-1) := by
    have := mul_nonneg (show 0 ≤ b-a by omega) (show 0 ≤ 2*p+a-2 by omega)
    nlinarith [mul_pos (show 0 < a by omega) (show 0 < p by omega)]
  nlinarith [mul_pos (show 0 < a-1 by omega) u]

theorem few (t a b : ℤ) (ha : 2 ≤ a) (hb : 1 ≤ b) (hab : b < a)
    (ht : b+2 ≤ t) (h : (t-b)*(t-b-1)*(t+a-2) = t*(t-1)*(t+a-2-2*b)) :
    a = 2 ∧ b = 1 := by
  have eq : (b+1)*(t+a-2) = 2*t*(a-1) := by
    apply mul_left_cancel₀ (show b ≠ 0 by omega)
    nlinarith
  by_cases s : a < t
  · by_cases k : a = 2
    · omega
    nlinarith [mul_nonneg (show 0 ≤ a-b-1 by omega) (show 0 ≤ t+a-2 by omega),
       mul_pos (show 0 < a-2 by omega) (show 0 < t-a by omega)]
  · nlinarith [mul_pos (show 0 < t-b-1 by omega) (show 0 < t+a-2 by omega),
       mul_nonneg (show 0 ≤ t by omega) (show 0 ≤ a-t by omega)]

#print axioms many
#print axioms few
end StrictDeletion
