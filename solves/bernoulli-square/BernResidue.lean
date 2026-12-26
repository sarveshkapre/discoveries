import BernFinal

namespace PrimBern

theorem valuation_two :
    Nat.Prime 1709 ∧ ∃ z : ℤ, value 1589 = z ∧
      z % 1709^3 = 806107956 ∧ (1709 : ℤ)^2 ∣ z ∧ ¬ (1709 : ℤ)^3 ∣ z := by
  refine ⟨by norm_num, -(Q : ℤ)*(1709 : ℤ)^2, ?_, ?_, dvd_mul_left _ _, ?_⟩
  · rw [evaluation]
    norm_num
  · decide +kernel
  · rw [Int.dvd_iff_emod_eq_zero]
    decide +kernel

#print axioms valuation_two
end PrimBern
