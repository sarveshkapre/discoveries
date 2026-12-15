import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The numeric step taking the Moon--Moser five-clique estimate and
the four-column obstruction to a density bound. Graph counting
and proof semantics are written out in the accompanying paper.
-/
namespace ReuseDensity

theorem gap {N D e z : ℚ} (hn : 0 < N) (hz : 0 ≤ z)
    (deg : 2 * e = N * D)
    (moon : 3 * N < 4 * D →
      N * D * (2*D-N) * (3*D-2*N) * (4*D-3*N) ≤ 120*z) :
    N^3 * (e - 3*N^2/8) ≤ 160*z := by
  by_cases high : 3*N < 4*D
  · have a : 0 ≤ 4*D-3*N := by linarith
    have b : 3*N/4 ≤ D := by linarith
    have c : N/2 ≤ 2*D-N := by linarith
    have d : N/4 ≤ 3*D-2*N := by linarith
    have hD : 0 ≤ D := by linarith
    have h2D : 0 ≤ 2*D-N := by linarith
    have prod : N*(3*N/4)*(N/2)*(N/4)*(4*D-3*N) ≤ 120*z := by
      apply le_trans _ (moon high)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left b hn.le)
          c (by positivity) (mul_nonneg hn.le hD))
          d (by positivity)
          (mul_nonneg (mul_nonneg hn.le hD) h2D)) a
    calc
      _ = (4/3 : ℚ) * (N*(3*N/4)*(N/2)*(N/4)*(4*D-3*N)) := by rw [show e = N*D/2 by linarith]; ring
      _ ≤ 160*z := by linarith
  · have eq : e ≤ 3*N^2/8 := by nlinarith
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr eq))
      (by positivity)

theorem sumBound {H : Type} (s : Finset H) (N : ℚ) (hn : 0 < N) (B : ℚ)
    (D e z : H → ℚ) (hz : ∀ i ∈ s, 0 ≤ z i)
    (deg : ∀ i ∈ s, 2 * e i = N * D i)
    (moon : ∀ i ∈ s, 3*N < 4*D i →
       N * D i * (2*D i-N) * (3*D i-2*N) * (4*D i-3*N) ≤ 120*z i)
    (bad : ∑ i ∈ s, z i ≤ 3 * B) :
    ∑ i ∈ s, N^3 * (e i - 3*N^2/8) ≤ 480*B := by
  calc
    _ ≤ ∑ i ∈ s, (160:ℚ)*z i :=
      Finset.sum_le_sum fun i hi => gap hn (hz i hi) (deg i hi) (moon i hi)
    _ = (160:ℚ) * ∑ i ∈ s, z i := (Finset.mul_sum ..).symm
    _ ≤ 480*B := by linarith

#print axioms gap
#print axioms sumBound

end ReuseDensity
