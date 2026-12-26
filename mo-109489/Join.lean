module

public import Completion

@[expose] public section

-- Apply only the proved hypotheses. The remaining hypothesis is explicit.

theorem CoveredComparison.remaining : OMA.R_mo_109489_R1.H2 → OMA.S_mo_109489.RegistryClaim := by
  exact OMA.R_mo_109489_R1.main Completion.construction
