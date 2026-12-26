import Unified

/-!
# One policy attaining both optima

The result keeps a particular witness throughout. Two independent existential
statements about feasible costs would not establish agreement of the shares.
-/

namespace Unified
open Seven CsirmazAudit

/-- One and the same concrete finite law. Even the random variables selected
    in the first six rounds agree before and after deletion. -/
theorem one_dealer :
    let D := policy (code data)
    0 < D.secretEntropy ∧ History.works D (7 / 4) ∧
      firstSix (pull D widen) (7 / 4) ∧
      (∀ p, Six.valid p → Six.run (pull D widen) p = pull (run D p) keep) ∧
      (∀ b, Six.feasible b → 7 / 4 ≤ b) ∧ (∀ b, Seven.feasible b → 7 / 4 ≤ b) := by
  obtain ⟨hPositive, hCycle, hLower⟩ := History.whole_cycle
  refine ⟨hPositive, hCycle, ?_, fun _ hp => run_eq _ hp, Six.lower, hLower⟩
  apply restrict_policy
  intro p hp
  exact ⟨perfect _ _ (concrete p hp), policy_share_bound (code data) p⟩

end Unified
