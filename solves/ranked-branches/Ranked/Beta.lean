import Ranked.Coordinates

/-!
# Integer beta integral

The recursion follows by differentiating x^(a+1)(1-x)^(b+1).
Both endpoints contribute zero.
-/

noncomputable section
open MeasureTheory
namespace Ranked

def beta (a b : ℕ) : ℝ := ∫ x, x^a * (1-x)^b ∂uniform

theorem step_beta (a b : ℕ) :
    (a+1:ℝ)*beta a (b+1) = (b+1:ℝ)*beta (a+1) b := by
  let f : ℝ → ℝ := fun x => (a+1:ℝ)*(x^a*(1-x)^(b+1))
  let g : ℝ → ℝ := fun x => (b+1:ℝ)*(x^(a+1)*(1-x)^b)
  have m : Continuous f := by unfold f; fun_prop
  have n : Continuous g := by unfold g; fun_prop
  have d (x : ℝ) :
      HasDerivAt (fun t : ℝ => t^(a+1)*(1-t)^(b+1)) (f x - g x) x := by
    convert! ((hasDerivAt_id' x).pow (a+1)).mul
      (((hasDerivAt_id' x).const_sub 1).pow (b+1)) using 1
    simp only [f, g, Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun x _ => d x) ((m.sub n).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub (m.intervalIntegrable _ _) (n.intervalIntegrable _ _)] at e
  simp only [sub_self, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_mul, f, g,
    intervalIntegral.integral_const_mul] at e
  rw [beta, beta, unit_integral, unit_integral]
  exact sub_eq_zero.mp e

theorem beta_eq (a b : ℕ) :
    beta a b = (a.factorial:ℝ)*b.factorial/(a+b+1).factorial := by
  induction b generalizing a with
  | zero =>
    rw [beta, unit_integral]
    simp only [pow_zero, mul_one, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _),
      sub_zero, Nat.factorial_zero, Nat.cast_one, Nat.add_zero, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add]
    have h : (a.factorial:ℝ) ≠ 0 := by positivity
    field_simp
  | succ b ih =>
    have h := step_beta a b
    rw [ih, show a+1+b = a+(b+1) by omega,
      Nat.factorial_succ a, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at h
    apply mul_left_cancel₀ (show (a+1:ℝ) ≠ 0 by positivity)
    rw [h, Nat.factorial_succ b, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    ring

end Ranked
