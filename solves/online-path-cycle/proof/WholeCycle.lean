import All
import ArrivalModel

/-!
# The policy on unrotated seatings

Only the analyst rotates an order. Transport the proof while keeping the entire
policy fixed, including the distribution of its random variables.
-/


namespace Seven.History

theorem realizes (C : Code) (hc : ∀ p, valid p → Sound C p) :
    0 < (policy C).secretEntropy ∧ works (policy C) (7 / 4) :=
  ⟨policy_positive C, transfer (policy C) (7 / 4) fun p hp =>
    ⟨perfect C p (hc p hp), policy_share_bound C p⟩⟩

/-- The very same finite policy works on the uncut cycle. Its cost reaches
    the lower bound against all finite policies, including nonlinear ones. -/
theorem whole_cycle :
    0 < (policy (code data)).secretEntropy ∧
    works (policy (code data)) (7 / 4) ∧
    (∀ b, feasible b → 7 / 4 ≤ b) := by
  obtain ⟨hPositive, hWorks⟩ := realizes _ concrete
  exact ⟨hPositive, hWorks, Seven.lower⟩

end Seven.History
