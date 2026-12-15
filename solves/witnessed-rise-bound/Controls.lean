import Reverse
open WitnessDescent.Reverse

/-- Intentional interruption. Running out of depth cannot certify the theorem. -/
example : closed 5 5 0 [] = false := by decide +kernel

/-- A check for a fresh upward step, followed by the exact completion in -+++. -/
example : (shift (-1) (shift 1 (shift 1 ⟨5,some ⟨-1,-1⟩⟩))).live = none := by rfl

/-- Stopping at a real candidate must itself be tested. -/
example : closed 5 3 1 [] = false := by decide +kernel

/-- Small exact controls for which no compiler-backed proof is needed. -/
theorem two_control : closed 2 17 0 [] = false := by decide +kernel
theorem two_complete : closed 2 19 0 [] = true := by decide +kernel
#print axioms two_complete
