import PAIndependent

/-! Consumer tests. The law starts at a single edge. Rooted comparison
can select the *second* child of the target, leaving the first unused. -/
open PA PA.Tree

example (x : ℝ) :
    independentProbability 2 x = hit x (fork tip tip) tip tip := rfl

example : Match (fork (fork tip tip) tip) [tip, fork tip tip] 3 := by
  refine Or.inr ⟨[tip], [], fork tip tip, 2, 1, rfl, ?_, rfl, rfl⟩
  exact Or.inr ⟨[], [], tip, 1, 1, rfl, rfl, rfl, rfl⟩

example {x c : ℝ} (h : ∀ g, sz g = 75 → probability g x ≤ c) :
    independentProbability 75 x ≤ c :=
  average_host (by decide) h

#print axioms PA.polynomial_gap
#print axioms PA.average_host
#print axioms PA.independent_gap
