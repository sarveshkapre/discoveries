module

public import Boundary
public import Uniform

@[expose] public section

-- Apply only the proved hypotheses. The remaining hypothesis is explicit.

theorem HammingComparison.remaining : OMA.R_mo_491521_R4.H3 → OMA.S_mo_491521.RegistryClaim := by
  exact OMA.R_mo_491521_R4.main Boundary.twoMarks Uniform.homogeneous
