import Dyadic
open SignedGreedy SignedGreedy.Dyadic

-- Two literal examples from Section 6.6 and a deliberately changed final digit.
example : rest 1 1 = [1,1,3,1,1,3,2] := by decide
example : rest 2 1 = copies [1,1,1,1,1,1,7] 4 ++
    copies [1,1,2,1,1,3,1,3] 2 ++ [2,2,2] := by decide
example : rest 1 1 ≠ [1,1,3,1,1,3,1] := by decide
example : (rest 2 1).length = 47 ∧ (rest 2 1).sum = 84 := by decide

#print Rule.Allowed
#print Greedy
#print gap
#print pair
#print dyadicRule
#print copies
#print row
#print rest
#check coefficients
#check rowForm
#check survives
#check conjecture611
#print axioms coefficients
#print axioms rowForm
#print axioms rowLaws
#print axioms balance
#print axioms exactMarks
#print axioms wrap
#print axioms word_greedy
#print axioms word_min
#print axioms survives
#print axioms conjecture611
