module

public import Mathlib

@[expose] public section

-- Adapted from the pinned Left to Solve statement. RegistryClaim names its proposition.

/-!
# The nth-root growth conjecture for OEIS A092687

Source: OEIS A092687, https://oeis.org/A092687.
The recurrence is the formula on the sequence page, with initial term 1
at index zero. In the conclusion the exponent is the real number 1/n.
-/

namespace OMA.S_oeis_a092687

open Finset Filter
open scoped Topology

abbrev RegistryClaim : Prop :=
    ∀ a : ℕ → ℕ, a 0 = 1 →
      (∀ n : ℕ, 0 < n →
        a n = ∑ k ∈ range (n/2+1), (n-k).choose k * 2^(n-2*k) * a k) →
      Tendsto (fun n : ℕ => (a n : ℝ)^((1:ℝ)/n)) atTop (𝓝 3)

end OMA.S_oeis_a092687

/-- A nonnegative integer sequence with the A092687 binomial recurrence and initial value one has nth-root limit three. -/
theorem OMA.solution : OMA.S_oeis_a092687.RegistryClaim := by
  sorry
