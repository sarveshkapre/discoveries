import Sweep
namespace WitnessDescent.Gate.Tight
theorem completed : tree 83 0 [] [] = true := by
  rw [show (83 : Nat) = 68+15 from rfl, ← run_eq]
  native_decide
#print axioms completed
end WitnessDescent.Gate.Tight
