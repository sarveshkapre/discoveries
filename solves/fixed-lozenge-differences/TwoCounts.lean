import AttainableArithmetic
import AttainableSide7
import AttainableSide10

namespace OMA.Lozenge.Attainable

/-- The two large counts are explicit hypotheses. Sides 7 and 10 are proved. -/
theorem reduction_to_two_counts
    (h34 : Fintype.card (OrbitSet 34 5) = 420273319904)
    (h37 : Fintype.card (OrbitSet 37 5) = 1006285011686) :
    NominalDomain 15 30 37 ∧
    (∀ s ≤ 30, Nonempty (Matching (37 - s) 15)) ∧
    (difference 15 30 37 : ZMod 3) = 1 ∧
    difference 15 30 37 ≠ sextupleFactorial 15 := by
  refine ⟨?_, stencil_attainable, attainable_diff_mod Side7.checked Side10.checked h34 h37,
    attainable_diff_ne Side7.checked Side10.checked h34 h37⟩
  intro s hs
  interval_cases s <;> decide

#print axioms reduction_to_two_counts
end OMA.Lozenge.Attainable
