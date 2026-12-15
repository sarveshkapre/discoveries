import Gate

namespace WitnessDescent.Gate
theorem checked : closed false 80 0 [] = true := by
  rw [show (80 : Nat) = 65 + 15 from rfl, ← run_eq]
  native_decide

theorem wide : closed true 104 0 [] = true := by
  rw [show (104 : Nat) = 89 + 15 from rfl, ← run_eq]
  native_decide

#print axioms checked
#print axioms wide
end WitnessDescent.Gate
