module

public import Mathlib

@[expose] public section

namespace InterpolationRecurrence

open Polynomial Filter Topology

/-- The nodes and data in the accepted A394578 statement. -/
noncomputable def interpolant (n : ℕ) : Polynomial ℝ :=
  Lagrange.interpolate (Finset.range (n + 1)) (fun i : ℕ => (i : ℝ) + 1)
    (fun i : ℕ => if i = 0 then (0 : ℝ) else 1)

/-- Kimberling's original sequence, including its zero at index zero. -/
noncomputable def term (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * (n : ℤ) - 1) * (interpolant n).eval ((n : ℝ) + 1 / 2)

/-- Mathar’s four-term recurrence holds at every index from three onward. -/
theorem mathar_recurrence (n : ℕ) (hn : 3 ≤ n) :
    (n : ℝ) * term n + 2 * (-2 * (n : ℝ) + 1) * term (n - 1) +
      16 * (-(n : ℝ) + 3) * term (n - 2) + 32 * (2 * (n : ℝ) - 7) * term (n - 3) = 0 := by
  sorry

/-- The interpolated value is twice a power of four minus a signed Catalan number. -/
theorem term_succ_eq (n : ℕ) :
    term (n + 1) = 2 * 4 ^ n - (-1 : ℝ) ^ n * (catalan n : ℝ) := by
  sorry

/-- The ratio of consecutive terms tends to four. -/
theorem ratio_tendsto_four : Tendsto (fun n : ℕ => term (n + 1) / term n) atTop (𝓝 4) := by
  sorry

end InterpolationRecurrence
