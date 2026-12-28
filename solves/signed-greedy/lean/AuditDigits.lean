import DigitGrowth
open SignedGreedy.Ternary Finset

#print value
#check word_class
#check survivors
#check first_stop
#check no_period
#print axioms word_class
#print axioms survivors
#print axioms first_stop
#print axioms expand
#print axioms block_separation
#print axioms no_period

example : value 4 0 = 240 ∧ value 4 1 = 3179 ∧ digit 4 1 = 2 := by decide
example : digit 5 0 = 2 := by decide
example : [digit 7 0,digit 7 1,digit 7 2,digit 7 3,digit 7 4,digit 7 5] =
    [0,1,1,1,0,2] ∧ value 7 5 = 3306568082 := by decide
example : #(classes 11 12) = 2048 := by exact class_count 11 12 (by decide)
