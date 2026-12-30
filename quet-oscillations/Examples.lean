module

public import QuetBudget

@[expose] public section

namespace Quet.Fast

theorem worked_example {b : ℕ → ℕ} (hb : FollowsRule b) : b 95 = 4118 := by
  rw [← value_of_rule hb 2 (by decide : 1 ≤ 95)]
  decide +kernel

theorem first_term {b : ℕ → ℕ} (hb : FollowsRule b) (k : ℕ) : value 1 k = b 1 :=
  value_of_rule hb k le_rfl

theorem depth_independent (k l : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    value n k = value n l := (value_eq k hn).trans (value_eq l hn).symm

end Quet.Fast

namespace Quet.Cut

theorem five_terms : budget (10^100) = 5 := by
  have h : budget (10^100) ≤ 5 := budget_le_iff.mpr (by decide +kernel)
  have h' : ¬ budget (10^100) ≤ 4 := fun h => (by decide +kernel : ¬ 10^100 ≤ ceiling 4) (budget_le_iff.mp h)
  omega

end Quet.Cut
