import Pair

namespace SignedGreedy

/-- A departure in a gap word, measured from the start of the word. -/
def Graph (w : List ℕ) (x d : ℕ) : Prop := ∃ u v, w = u ++ d :: v ∧ x = u.sum

/-- A skipped integer strictly before the endpoint of a gap word. -/
def Hole (w : List ℕ) (x : ℕ) : Prop := x < w.sum ∧ ¬ ∃ d, Graph w x d

end SignedGreedy
