import DyckAlgebra

namespace DyckAlgebra

/-- Clearing the forest variable in Peter Master's cluster equation yields
    the cubic derived from adjacent siblings. Here z = x*f, and marking
    an occurrence replaces its weight by t-1 in the cluster equation. -/
theorem cluster_forest_equations {R : Type*} [CommRing R] (x t f : R) :
    let z := x*f
    (z-x-z^2)*(1-(t-1)*x*(1+x)*z) - (t-1)*x^2*z^3 = x*cubic x t f := by
  dsimp [cubic]
  ring

end DyckAlgebra

#print axioms DyckAlgebra.cluster_forest_equations
