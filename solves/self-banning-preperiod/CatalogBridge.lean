import Preperiod
import OMAStatements.S_oeis_a398589

/-- The remaining preperiod conjecture using the catalog's merged definition of a row. -/
theorem A398589.catalog_positive_preperiod :
    ∀ k : ℕ, 2 < k → ∀ r : ℕ → ℕ, OMA.S_oeis_a398589.IsRow k r →
      ∀ p : ℕ, 0 < p → ∃ t : ℕ, r (t + p) ≠ r t :=
  A398589.positive_preperiod

#print axioms A398589.catalog_positive_preperiod
