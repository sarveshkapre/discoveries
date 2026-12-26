module
-- AICR Lean source adapted for Lean 4.36 module checking. See README for the original revision.

public import WeakPrivacy
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

namespace AICR0075

open Filter WeakPrivacy

/-- The question on p. 7 of Beimel, Ishai, Kushilevitz and Li.
A single sublogarithmic function bounds the log alphabet size of every party.
The two dealer conditions in Definition 2.2 are bundled in WeakThreshold. -/
def SublogThresholdSharing : Prop :=
  ∃ size : ℕ → ℝ,
    Tendsto (fun n : ℕ => size n / Real.logb 2 (n : ℝ)) atTop (nhds 0) ∧
    ∀ n : ℕ, 2 ≤ n →
      ∃ (Share : Fin n → Type) (alphabets : ∀ i, Fintype (Share i))
        (Coin : Bool → Type) (coins : ∀ b, Fintype (Coin b)),
        letI := coins
        ∃ D : Dealer Share Coin, D.WeakThreshold (n - 1) ∧
          ∀ i : Fin n, Real.logb 2 (@Fintype.card (Share i) (alphabets i) : ℝ) ≤ size n

end AICR0075
