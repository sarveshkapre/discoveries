import Variation.Powers

/-!
# A moment increment for disjoint choices

For a branch of value x and a remainder of value y, we want the cost
of raising their sum to the p-th power. Only the coefficient on x^p
must be independent of p. The other term factors into a first moment
of x and a lower moment of y.
-/

noncomputable section
namespace Variation

private theorem small_power {x : ℝ} (h : 0 ≤ x) (p : ℕ) :
    (1 + x)^p * (1 - p*x) ≤ 1 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ,mul_assoc,Nat.cast_succ]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity : 0 ≤ (1+x)^p)) ih
    nlinarith [mul_nonneg (by positivity : 0 ≤ (p:ℝ)) (sq_nonneg x)]

theorem small_part {x y : ℝ} {p : ℕ} (hp : 0 < p) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : 2*p*x ≤ y) : (x+y)^p ≤ 2*y^p := by
  have e : (1 + 1/(2*(p:ℝ)))^p ≤ 2 := by
    have t := small_power (by positivity : 0 ≤ 1/(2*(p:ℝ))) p
    rw [show (p:ℝ)*(1/(2*p)) = 1/2 by field_simp] at t
    linarith
  have g : x+y ≤ (1+1/(2*(p:ℝ)))*y := by
    rw [add_mul,one_mul,add_comm y,one_div,inv_mul_eq_div]
    exact add_le_add (by rw [le_div_iff₀ (by positivity),mul_comm]; exact h) le_rfl
  refine (pow_le_pow_left₀ (by positivity) g p).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right e (by positivity)

theorem two_parts {x y : ℝ} {p : ℕ} (hp : 0 < p) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^p ≤ (1+2*(p:ℝ))^p * x^p + 2*y^p := by
  rcases le_total (2*p*x) y with h | h
  · exact (small_part hp hx hy h).trans (le_add_of_nonneg_left (by positivity))
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity : 0 ≤ 2*y^p))
    rw [← mul_pow,add_mul,one_mul]
    exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl h) _

theorem raise_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (q : ℕ) :
    (x+y)^(q+1) ≤ y^(q+1) + ((q:ℝ)+1)*x*(x+y)^q := by
  induction q with
  | zero => simp [add_comm]
  | succ q ih =>
    rw [pow_succ _ (q+1),pow_succ y (q+1),Nat.cast_succ]
    have h := mul_le_mul_of_nonneg_right ih hy
    have d := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hx : y ≤ x+y)
      (by positivity : 0 ≤ ((q:ℝ)+1)*x*(x+y)^q)
    rw [pow_succ _ q] at h ⊢
    linarith

/-- The coefficient is deliberately large. It appears only on the mixed term. -/
def mix (q : ℕ) : ℝ := ((q:ℝ)+1) * (1+2*((q:ℝ)+1))^q

theorem mix_nonneg (q : ℕ) : 0 ≤ mix q := by unfold mix; positivity

theorem increment {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (q : ℕ) :
    (x+y)^(q+1) ≤ y^(q+1) + (2*x^(q+1) + mix q*x*y^q) := by
  have h := mix_nonneg q
  rcases le_total (2*((q:ℝ)+1)*y) x with u | u
  · have g := small_part (show 0 < q+1 by omega) hy hx (by simpa using u)
    rw [add_comm y] at g
    linarith [pow_nonneg hy (q+1), mul_nonneg (mul_nonneg h hx) (pow_nonneg hy q)]
  · have v : x+y ≤ (1+2*((q:ℝ)+1))*y := by linarith
    have d := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) v q)
      (by positivity : 0 ≤ ((q:ℝ)+1)*x)
    rw [mul_pow] at d
    unfold mix
    linarith [raise_bound hx hy q, pow_nonneg hx (q+1)]

end Variation
