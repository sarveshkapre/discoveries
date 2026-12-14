import BothStencils
import Fixed8
import Fixed11
import Fixed34
import Fixed35
import Fixed37
import Fixed38

namespace OMA.Lozenge.Attainable

/-- The order-30 and order-31 stencils consist entirely of attainable sides.
Six orbit counts use native evaluation. -/
theorem both_stencils :
    (NominalDomain 15 30 37 ∧
     (∀ s ≤ 30, Nonempty (Matching (37 - s) 15)) ∧
     (difference 15 30 37 : ZMod 3) = 1 ∧
     difference 15 30 37 ≠ sextupleFactorial 15) ∧
    (NominalDomain 15 31 38 ∧
     (∀ s ≤ 31, Nonempty (Matching (38 - s) 15)) ∧
     (difference 15 31 38 : ZMod 3) = 2 ∧
     difference 15 31 38 ≠ 0) :=
  ⟨reduction_to_two_counts fixed34 fixed37,
    odd_of_counts fixed8 fixed11 fixed34 fixed35 fixed37 fixed38⟩

#print axioms both_stencils

end OMA.Lozenge.Attainable
