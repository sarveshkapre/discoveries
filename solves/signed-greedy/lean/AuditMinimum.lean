import LastTwo
import Peak
import Balanced
import Six

/-! Check the precise hypotheses and the strict boundaries of the new tests. -/
open SignedGreedy
#print Rule.partialSum
#print Rule.fwdCost
#print Rule.backCost
#check @periodic_of_peak
#check @periodic_of_backward_le
#print axioms periodic_of_peak
#print axioms periodic_of_backward_le
#check @periodic_of_two
#check @periodic_of_backward
#check @periodic_of_forward
#print axioms periodic_of_two
#print axioms periodic_of_backward
#print axioms periodic_of_forward

namespace MinimumExamples

private def four (a b : ℤ) : Rule where
  h := 3
  c := fun i => match i with
    | 0 => a
    | 1 => b
    | _ => -2-a-b
  u := 3
  width := by decide
  last := by decide

example {a : ℕ → ℤ} (g : Greedy (four (-2) 6) a) : PeriodicGaps a :=
  periodic_of_forward g (by decide) (by decide)

example {a : ℕ → ℤ} (g : Greedy (four (-3) 6) a) : PeriodicGaps a :=
  periodic_of_backward g (by decide) (by decide)

example : let r := four (-3) 7
    r.total = 1 ∧ r.fwdCost = |r.u| ∧ r.backCost = r.u := by decide

example {a : ℕ → ℤ} (g : Greedy (four (-3) 7) a) : PeriodicGaps a :=
  periodic_of_backward_le g (by decide) (by decide) (by decide)

private def smallPeak : Rule where
  h := 4
  c := fun i => match i with
    | 0 => -2
    | 1 => 1
    | 2 => -1
    | _ => 6
  u := -3
  width := by decide
  last := by decide

example : smallPeak.fwdCost = 5 := by decide

example {a : ℕ → ℤ} (g : Greedy smallPeak a) : PeriodicGaps a :=
  periodic_of_peak g (by decide) (by decide) (by
    intro k hk
    change k < 3 at hk
    have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    rcases this with h | h | h <;> subst k <;> decide)

private def five : Rule where
  h := 4
  c := fun i => match i with
    | 0 => -7
    | 1 => 5
    | 2 => 9
    | _ => -4
  u := -2
  width := by decide
  last := by decide

example {a : ℕ → ℤ} (g : Greedy five a) : PeriodicGaps a :=
  periodic_of_two g (by decide) (by decide) (by decide)

example : let r := Six.rule
    r.total = 1 ∧ r.h = 5 ∧ r.u = -3 ∧ r.fwdCost = 17 ∧ r.backCost = 15 := by decide

end MinimumExamples
