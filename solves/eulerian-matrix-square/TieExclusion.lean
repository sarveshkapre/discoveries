import Mathlib

/-! At the adjacent-term ties used in the November 2026 version
    the normalized variable cannot be a zero of a monic integral
    polynomial. This statement is separate from the revised argument. -/
namespace TieExclusion
open Polynomial

theorem forbidden (P : ℤ[X]) (hP : P.Monic) (z : ℚ)
    (hz : 0 < z) (lt : z < 1) : aeval (-z) P ≠ 0 := by
  intro hr
  obtain ⟨a,e,_⟩ := exists_integer_of_is_root_of_monic hP hr
  have eq : -z = (a:ℚ) := by simpa using e
  have h₁ : a < 0 := by exact_mod_cast (show (a:ℚ) < 0 by linarith)
  have h₂ : -1 < a := by exact_mod_cast (show (-1:ℚ) < a by linarith)
  omega

theorem tie (P : ℤ[X]) (hP : P.Monic) (j m : ℕ) (hj : 0 < j) (hm : 0 < m)
    (z : ℚ) (h : (j:ℚ)^m = ((j:ℚ)+1)^m*z) : aeval (-z) P ≠ 0 := by
  have denom : 0 < ((j:ℚ)+1)^m := by positivity
  have e : z = ((j:ℚ)/((j:ℚ)+1))^m := by
    rw [div_pow]
    exact (eq_div_iff denom.ne').mpr (by rw [mul_comm]; exact h.symm)
  rw [e]
  apply forbidden _ hP _ (by positivity)
  apply pow_lt_one₀ (by positivity) _ hm.ne'
  rw [div_lt_one (by positivity)]
  linarith

#print axioms forbidden
#print axioms tie
end TieExclusion
