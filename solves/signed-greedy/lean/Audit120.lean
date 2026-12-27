import Counterexample
open SignedGreedy SignedGreedy.Six

#print rule
#print Rule.total
#print Rule.mark
#print Rule.Allowed
#print Greedy
#print PeriodicGaps
#check seed
#check cycle_step
#check exact_jumps
#check counterexample
#check conjecture120_false
#print axioms seed
#print axioms Frame.go
#print axioms traverse
#print axioms leave
#print axioms cycle_step
#print axioms exact_jumps
#print axioms counterexample
#print axioms conjecture120_false

-- Check the coefficients in order, an actual occurrence, and an incorrect seed.
example : (List.range 5).map rule.c ++ [rule.u] = [-15,13,2,16,-12,-3] := by decide
example {a : ℕ → ℤ} (g : Greedy rule a) : a 212 ≠ 499 := by
  have h := (seed g).2.2.2.2.1
  omega
example {a : ℕ → ℤ} (g : Greedy rule a) : gap a 590 = 250 ∧ a 591 = 1498 := by
  obtain ⟨N,_,eq,t,d⟩ := exact_jumps g 1
  simp only [pow_one, Nat.cast_one] at eq t d
  have e : N = 592 := by omega
  subst N
  change gap a 590 = _ at d
  change a 591 = _ at t
  omega
