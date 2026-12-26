module
-- AICR Lean source adapted for Lean 4.36 module checking. See README for the original revision.

public import Statement
public import ModFive

@[expose] public section

namespace AICR0075

open WeakPrivacy.ModFive

/-- Five symbols per participant witness the existential threshold-sharing claim. -/
theorem sublogThresholdSharing : SublogThresholdSharing := by
  refine ⟨fun _ => Real.logb 2 (Fintype.card Symbol : ℝ), share_size_sublogarithmic, ?_⟩
  intro n hn
  exact ⟨fun _ => Symbol, fun _ => inferInstance, fun b => ↥(table n b),
    fun _ => inferInstance, scheme hn, scheme_weakThreshold hn, fun _ => le_rfl⟩

#print axioms sublogThresholdSharing

end AICR0075
