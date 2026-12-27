import Density
open SignedGreedy SignedGreedy.Six

#print countTo
#check separate
#check no_density
#print axioms separate
#print axioms no_density

-- A truncation one candidate too soon must fail the executable seed test.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2500000 in
example : Prefix.verify (Prefix.scan 494) = false := by decide +kernel

-- A wrong growth factor (4 instead of 5) fails at the second jump.
example {a : ℕ → ℤ} (g : Greedy rule a) : gap a 590 ≠ 200 := by
  obtain ⟨N,_,eq,_,d⟩ := exact_jumps g 1
  simp only [pow_one, Nat.cast_one] at eq d
  have e : N = 592 := by omega
  subst N
  change gap a 590 = _ at d
  omega
