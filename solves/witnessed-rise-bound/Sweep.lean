import Reverse

/-! Optional compiler-backed evaluation, separate from the soundness proof. -/
namespace WitnessDescent.Reverse

theorem search_four : closed 4 60 0 [] = true := by native_decide

#print axioms search_four
end WitnessDescent.Reverse
