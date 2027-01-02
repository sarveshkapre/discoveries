import Reduction
import FiniteCheck

/-!
# A second exception in A218976

Only the finite block calculation in FiniteCheck uses compiler trust.
-/

namespace StrictFactorial

open OMA.S_oeis_a218976_c2

/-- The exception after index five is first attained at 58. -/
theorem first_additional_exception :
    a 58 = 533792964192497 ∧
      ∀ m, 1 ≤ m → m < 58 → m ≠ 5 → a m % 5 = 1 :=
  values finiteCheck

/-- Refutation of the increasing version of Cano's conjecture. -/
theorem disproof : ¬ (∀ n, 1 ≤ n → n ≠ 5 → a n % 5 = 1) :=
  disproof_of_cover finiteCheck

end StrictFactorial

#print axioms StrictFactorial.all_good
#print axioms StrictFactorial.least_choice
#print axioms StrictFactorial.disproof_of_cover
#print axioms StrictFactorial.first_additional_exception
#print axioms StrictFactorial.disproof
