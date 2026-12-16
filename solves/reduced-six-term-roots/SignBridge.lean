import Mathlib.Tactic

namespace SixTermSign

/-- The Wronskian of the two quadratics with common linear coefficient. -/
theorem wronskian_identity (p q r t k x : ℝ) :
    (-k + 2*q*x) * (r-k*x+t*x^2) - (p-k*x+q*x^2) * (-k + 2*t*x) =
    k*(p-r) + 2*(q*r-p*t)*x + k*(t-q)*x^2 := by ring

/-- Strict coefficient separation makes the Wronskian positive on the whole line. -/
theorem wronskian_positive {p q r t k : ℝ} (hk : 0 < k) (ht : q < t)
    (h : (p*t-q*r)^2 < k^2*(p-r)*(t-q)) (x : ℝ) :
    0 < k*(p-r) + 2*(q*r-p*t)*x + k*(t-q)*x^2 := by
  have hlead := mul_pos hk (sub_pos.mpr ht)
  apply (mul_pos_iff_of_pos_left hlead).mp
  calc
    0 < (k*(t-q)*x + (q*r-p*t))^2 + (k^2*(p-r)*(t-q)-(p*t-q*r)^2) :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sub_pos.mpr h)
    _ = k*(t-q)*(k*(p-r) + 2*(q*r-p*t)*x + k*(t-q)*x^2) := by ring

/-- In the endpoint alternative one of the two constant coefficients is zero. -/
theorem endpoint_separation {p q t r k C : ℝ} (hp : 0 < p) (ht : 0 < t)
    (hr : 0 < r) (hc : 0 < C) (lower : 4*r*t*C < k^2)
    (endpoint : t*p < r*C*(2*t-q)) :
    q < 2*t ∧ (p*(2*t)-q*0)^2 < k^2*(p-0)*(2*t-q) := by
  have pos := lt_trans (mul_pos ht hp) endpoint
  have hd : 0 < 2*t-q := pos_of_mul_pos_right pos (mul_pos hr hc).le
  refine ⟨sub_pos.mp hd, ?_⟩
  have first := mul_lt_mul_of_pos_left endpoint (show 0 < 4*t*p by positivity)
  have second := mul_lt_mul_of_pos_right lower (mul_pos hp hd)
  calc
    (p*(2*t)-q*0)^2 = (4*t*p)*(t*p) := by ring
    _ < (4*t*p)*(r*C*(2*t-q)) := first
    _ = (4*r*t*C)*(p*(2*t-q)) := by ring
    _ < k^2*(p*(2*t-q)) := second
    _ = k^2*(p-0)*(2*t-q) := by ring

#print axioms wronskian_identity
#print axioms wronskian_positive
#print axioms endpoint_separation

end SixTermSign
