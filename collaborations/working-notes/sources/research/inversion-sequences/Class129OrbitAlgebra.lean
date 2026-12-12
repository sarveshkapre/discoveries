module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Class129

variable {K : Type*} [Field K]

/-- Eliminate the diagonal count from the two values at the roots of the
prepending kernel. See equation (L1) in the written proof. -/
theorem pairedKernel_cancel (u v M total ju jv : K)
    (hu : u ≠ 1) (hv : v ≠ 1)
    (parameter : u * v * M = u * v + (u + v) * (1 - (u + v)))
    (equation :
      (u + M) * (total * u + (1 - u) * ju) -
        (v + M) * (total * v + (1 - v) * jv) =
      (u - v) * (total + M + u * v)) :
    (u + v - u ^ 2) * ju - (u + v - v ^ 2) * jv =
      (u - v) * (u * v - (total - 1) * (u + v)) := by
  have factor : (1 - u) * (1 - v) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (Ne.symm hu)) (sub_ne_zero.mpr (Ne.symm hv))
  apply mul_left_cancel₀ factor
  linear_combination u * v * equation -
    ((1 - u) * ju - (1 - v) * jv + (total - 1) * (u - v)) * parameter

/-- The left recurrence becomes an affine update after the two kernel
roots are written as successive points on the orbit. -/
theorem pairedKernel_affine (u v y b ju jv : K)
    (hu : u ≠ 0) (hy : y ≠ 0) (hd : y - (y - 1) * v ≠ 0)
    (orbit : v = (y - 1) * u)
    (equation :
      (u + v - u ^ 2) * ju - (u + v - v ^ 2) * jv =
      (u - v) * (u * v - b * (u + v))) :
    jv = ((y - u) / (y - (y - 1) * v)) * ju +
      (1 - (y - u) / (y - (y - 1) * v)) * (b - v / y) := by
  have reduced : (y - u) * ju - (y - (y - 1) * v) * jv = (2 - y) * u * (v - b * y) := by
    apply mul_left_cancel₀ hu
    rw [orbit] at equation ⊢
    linear_combination equation
  have weight : 1 - (y - u) / (y - (y - 1) * v) =
      (2 - y) * u * y / (y - (y - 1) * v) := by
    field_simp [hd]
    rw [orbit]
    ring
  have value : jv = ((y - u) * ju - (2 - y) * u * (v - b * y)) /
      (y - (y - 1) * v) := by
    apply (eq_div_iff hd).2
    linear_combination -reduced
  rw [value, weight]
  field_simp [hy, hd]
  ring

/-- In the variable k = z ξ the right affine coefficient is a simple
rational function. Reflection k ↦ 1 - k reverses the orbit. -/
def rightOrbitSlope (z k : K) : K := (z - k * (1 - k) ^ 2) / (k ^ 2 * (1 - k))

theorem reflected_slope (z k : K) :
    rightOrbitSlope z (1 - k) = (z - k ^ 2 * (1 - k)) / (k * (1 - k) ^ 2) := by
  simp [rightOrbitSlope, mul_comm]

/-- The left affine coefficient is the quotient of the right coefficients
at a point and its reflection. -/
theorem left_slope_ratio (z k : K)
    (hz : z ≠ 0) (hk : k ≠ 0) (hc : 1 - k ≠ 0) (hrev : z - k ^ 2 * (1 - k) ≠ 0) :
    let y := 1 / (1 - k)
    let v := k / z - y
    let u := v / (y - 1)
    (y - u) / (y - (y - 1) * v) =
      rightOrbitSlope z k / rightOrbitSlope z (1 - k) := by
  dsimp only
  rw [reflected_slope]
  have hy : 1 / (1 - k) - 1 ≠ 0 := by
    intro h
    field_simp [hc] at h
    apply hk
    linear_combination h
  have hd : 1 / (1 - k) - (1 / (1 - k) - 1) *
      (k / z - 1 / (1 - k)) = (z - k ^ 2 * (1 - k)) / (z * (1 - k) ^ 2) := by
    field_simp [hz, hc]
    ring
  rw [hd]
  unfold rightOrbitSlope
  field_simp [hz, hk, hc, hrev, hy]
  ring

/-- Parametrize the fractional-linear map so that one step multiplies r
by q. -/
def orbitArgument (q r : K) : K := (1 + q) * (1 - r / q) / (1 - r)

theorem orbitArgument_step (q r : K)
    (hq : q ≠ 0) (hc : 1 + q ≠ 0) (hr : 1 - r ≠ 0) (hqr : 1 - q * r ≠ 0) :
    1 / (1 - (q / (1 + q) ^ 2) * orbitArgument q r) = orbitArgument q (q * r) := by
  unfold orbitArgument
  have denominator :
      1 - (q / (1 + q) ^ 2) * ((1 + q) * (1 - r / q) / (1 - r)) =
        (1 - q * r) / ((1 + q) * (1 - r)) := by
    field_simp [hq, hc, hr]
    ring
  rw [denominator]
  field_simp [hq, hc, hr, hqr]

end Class129
