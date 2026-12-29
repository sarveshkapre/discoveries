import QuintDensity

/-! Axiom checks and tests of the exact rule and indexing convention. -/
open SignedGreedy.Quint
#print axioms start_verified
#print axioms restart_verified
#print axioms Plan.sound
#print axioms Table.realize
#print axioms Table.count
#print axioms base
#print axioms Launch.advance
#print axioms exact_jumps
#print axioms unbounded
#print axioms result
#print axioms arbitrarily_high
#print axioms density_interval
#print axioms density_subsequence
#print axioms no_density
#print axioms concrete

example : (rule (coef 0)).c 0 = -134442 ∧ (rule (coef 0)).c 1 = 134442 ∧
    (rule (coef 0)).c 2 = 134435 ∧ (rule (coef 0)).c 3 = -134428 ∧
    (rule (coef 0)).u = -6 := by decide
example : rank 0 0 = 7094956394 ∧ width 0 0 = 1773512763 ∧
    right 0 0 + 1 = 12416245408 ∧ width 0 1 = 39739100364776 := by decide
example : (rule (coef 1)).total = 1 ∧ coef 1 = 414378 := by decide
