import Blocks

/-!
The only compiler-trusting step in this local formalization. The evaluator
runs the Boolean checker defined in Blocks.lean. Every mathematical
implication from this Boolean equality is proved separately in Soundness.
-/

namespace StrictFactorial

theorem finiteCheck : cover 24 0 0 = true := by native_decide

end StrictFactorial

#print axioms StrictFactorial.finiteCheck
