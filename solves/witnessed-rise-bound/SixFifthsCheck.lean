import Reverse

namespace WitnessDescent.Reverse
theorem search_five : closed 5 82 0 [] = true := by
  rw [show (82 : Nat) = 64 + 18 from rfl, ← run_eq]
  native_decide

#print axioms search_five
end WitnessDescent.Reverse
