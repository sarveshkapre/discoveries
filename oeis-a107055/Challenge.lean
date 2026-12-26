module

public import Mathlib

@[expose] public section

-- Adapted from the pinned Left to Solve statement. Claim names only its proposition.

/-!
# Paul Hanna's ratio conjecture for OEIS A107055

Source: https://oeis.org/A107055, with offset one. Lean index `n` is
OEIS index `n + 1`.
The rational triangle in the definition is the inverse of the lower-triangular
power matrix `(k^j)`, as described at https://oeis.org/A079901. Its row `k`
evaluated at `x` is the `k`th row of the solution to the system with right
hand side `(x^k)`. The recurrence below is forward substitution in that system.
The defining sum over the coefficients of row `k` ends at `j = k`.
-/

namespace OMA.S_oeis_a107055

open Finset Filter
open scoped Topology

noncomputable def inverseRow (x : ℝ) (k : ℕ) : ℝ :=
  (x ^ k - ∑ j : Fin k, (k : ℝ) ^ j.val * inverseRow x j.val) / (k : ℝ) ^ k
termination_by k
decreasing_by exact j.isLt

noncomputable def a (n : ℕ) : ℤ := ⌊∑' k : ℕ, inverseRow ((n + 1 : ℕ) : ℝ) k⌋

abbrev Claim : Prop :=
    Tendsto (fun n : ℕ => (a (n + 1) : ℝ) / (a n : ℝ)) atTop
      (𝓝 (Real.exp (Real.exp (-1))))

end OMA.S_oeis_a107055

/-- The ratio of successive terms of the sequence obtained by summing the rows of the inverse power triangle at successive arguments and taking floors tends to exp(1/e). -/
theorem OMA.solution : OMA.S_oeis_a107055.Claim := by
  sorry
