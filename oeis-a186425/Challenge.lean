module

public import Mathlib

@[expose] public section

-- Adapted from the pinned Left to Solve statement. RegistryClaim names its proposition.

/-!
# The consecutive-term ratio for OEIS A186425

Source: OEIS A186425, https://oeis.org/A186425.
Granvik's defining triangle is A179748, https://oeis.org/A179748.
The antidiagonal `a n` below uses the OEIS index `n+1`.
-/

namespace OMA.S_oeis_a186425

open Finset Filter
open scoped Topology

abbrev RegistryClaim : Prop :=
    ∀ T : ℕ → ℕ → ℕ,
      (∀ n : ℕ, 0 < n → T n 1 = 1) →
      (∀ n k : ℕ, n < k → T n k = 0) →
      (∀ n k : ℕ, 1 < k → k ≤ n →
        T n k = ∑ j ∈ range (k-1), T (n-(j+1)) (k-1)) →
      let a n := ∑ k ∈ range (n+1), T (n+1-k) (k+1)
      Tendsto (fun n : ℕ => (a (n+1) : ℝ) / a n) atTop (𝓝 ((1+Real.sqrt 5)/2))

end OMA.S_oeis_a186425

/-- For a triangle satisfying Granvik’s recurrence and boundary conditions, the ratio of successive antidiagonal sums tends to the golden ratio. -/
theorem OMA.solution : OMA.S_oeis_a186425.RegistryClaim := by
  sorry
