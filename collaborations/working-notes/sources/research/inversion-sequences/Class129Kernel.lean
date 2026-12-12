module

public import Class129Recurrence
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Class129

open scoped BigOperators

variable {R : Type*} [CommRing R]

def weightedPaths : ℕ → R → R → ℕ → ℕ → R
  | 0, x, y, gap, high => x ^ gap * y ^ high
  | n + 1, x, y, gap, high => rightStep (weightedPaths n x y) gap high

theorem weightedPaths_one (n gap high : ℕ) :
    weightedPaths n (1 : R) 1 gap high = (rightCount n gap high : R) := by
  induction n generalizing gap high with
  | zero => simp [weightedPaths, rightCount]
  | succ n ih => simp [weightedPaths, rightCount, rightStep, ih]

private theorem rightStep_mul (value : R) (f : ℕ → ℕ → R) (gap high : ℕ) :
    rightStep (fun a b => value * f a b) gap high = value * rightStep f gap high := by
  simp only [rightStep, Finset.mul_sum, mul_add]

private theorem rightStep_add (f g : ℕ → ℕ → R) (gap high : ℕ) :
    rightStep (fun a b => f a b + g a b) gap high = rightStep f gap high + rightStep g gap high := by
  simp only [rightStep, Finset.sum_add_distrib]
  ac_rfl

private theorem rightStep_sub (f g : ℕ → ℕ → R) (gap high : ℕ) :
    rightStep (fun a b => f a b - g a b) gap high = rightStep f gap high - rightStep g gap high := by
  simp only [rightStep, Finset.sum_sub_distrib]
  abel

/-- The cross-multiplied functional equation holds coefficientwise, even
when one of the divided differences is evaluated at equal arguments. -/
theorem weightedPaths_kernel (n gap high : ℕ) (x y : R) :
    (1 - x) * (y - x) * weightedPaths (n + 1) x y gap high =
    x * y * (y - x) * (weightedPaths n 1 y gap high - weightedPaths n x y gap high) +
    (1 - x) * (y ^ 2 * weightedPaths n 1 y gap high - x ^ 2 * weightedPaths n 1 x gap high) := by
  induction n generalizing gap high with
  | zero =>
    have upper := geom_sum₂_mul y x (high + 2)
    rw [show high + 2 - 1 = high + 1 by omega] at upper
    simp only [mul_comm (y ^ _) (x ^ _), pow_succ x (high + 1), pow_succ x high,
      pow_succ y (high + 1), pow_succ y high] at upper
    have lower := geom_sum_mul_neg x gap
    have lowerSum :
        (∑ a ∈ Finset.range gap, x ^ (a + 1) * y ^ (high + 1)) =
          x * (y ^ high * y) * ∑ a ∈ Finset.range gap, x ^ a := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [pow_succ, pow_succ y]
      ring
    simp only [weightedPaths, rightStep, one_pow, one_mul, lowerSum]
    linear_combination (1 - x) * upper + (x * (y ^ high * y) * (y - x)) * lower
  | succ n ih =>
    change (1 - x) * (y - x) * rightStep (weightedPaths (n + 1) x y) gap high =
      x * y * (y - x) * (rightStep (weightedPaths n 1 y) gap high - rightStep (weightedPaths n x y) gap high) +
      (1 - x) * (y ^ 2 * rightStep (weightedPaths n 1 y) gap high - x ^ 2 * rightStep (weightedPaths n 1 x) gap high)
    rw [← rightStep_mul, ← rightStep_sub, ← rightStep_mul (y ^ 2),
      ← rightStep_mul (x ^ 2), ← rightStep_sub, ← rightStep_mul (x * y * (y - x)),
      ← rightStep_mul (1 - x), ← rightStep_add]
    congr 1
    funext a b
    exact ih a b

/-- The right-growing generating function, with indeterminates supplied
as elements of the coefficient ring. -/
def rightSeries (x y : R) : PowerSeries R :=
  PowerSeries.mk fun n => weightedPaths n x y 0 0

theorem rightSeries_kernel (x y : R) :
    PowerSeries.C ((1 - x) * (y - x)) * (rightSeries x y - 1) =
      PowerSeries.X *
        (PowerSeries.C (x * y * (y - x)) * (rightSeries 1 y - rightSeries x y) +
          PowerSeries.C (1 - x) *
            (PowerSeries.C (y ^ 2) * rightSeries 1 y - PowerSeries.C (x ^ 2) * rightSeries 1 x)) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [rightSeries, weightedPaths]
  | succ n =>
    simpa only [PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, map_add,
      map_sub (PowerSeries.coeff (R := R) n), map_sub (PowerSeries.coeff (R := R) (n + 1)),
      PowerSeries.coeff_one, Nat.succ_ne_zero, if_false, sub_zero, rightSeries, PowerSeries.coeff_mk]
      using weightedPaths_kernel n 0 0 x y

end Class129
