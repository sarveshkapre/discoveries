module
-- Adapted from the Apache 2.0 sources cited in the README. Module headers and imports were updated.

public import MatchOrders
public import MatchCaseAAOO
public import MatchCaseAOAO
public import MatchCaseAOOA
public import MatchCaseOAAO
public import MatchCaseOAOA
public import MatchCaseOOAA

@[expose] public section

namespace MatchProjected

/-- On three distinct residual pairs, this four-gate window cannot realize the required
acceptances and reject every independent subset of the six terminals. -/
theorem no_realizes {c o s t ts} : ¬ Realizes c o s t ts := by
  intro h
  have yes := h.window_true
  rcases six_orders o h.operations with d|d|d|d|d|d
  · rw [d, window_AAOO] at yes
    contradiction
  · rw [d, window_AOAO] at yes
    contradiction
  · rw [d, window_AOOA] at yes
    contradiction
  · rw [d, window_OAAO] at yes
    contradiction
  · rw [d, window_OAOA] at yes
    contradiction
  · rw [d, window_OOAA] at yes
    contradiction

#print axioms no_realizes
end MatchProjected
