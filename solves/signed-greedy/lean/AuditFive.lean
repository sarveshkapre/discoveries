import FiveGrowth

open SignedGreedy SignedGreedy.Five
#print rule
#print count
#print Stops
#print Never
#check initial
#check Start.next
#check stage
#check exact_gap
#check exact_preperiod
#check periodic_iff
#check unbounded_iff
#check superpolynomial
#print axioms stage
#print axioms exact_gap
#print axioms exact_preperiod
#print axioms periodic_iff
#print axioms unbounded_iff
#print axioms superpolynomial

-- A concrete consequence, with no seed supplied as a hypothesis.
theorem example_71 :
    ∃ a : ℕ → ℤ, Greedy (rule 67) a ∧ gap a 6923127392 = 3306568082 ∧
      Alternating a 6923127393 ∧
      ∀ k d : ℕ, 0 < d → (∀ j, k ≤ j → gap a (j+d) = gap a j) → 6923127393 ≤ k := by
  obtain ⟨a,g⟩ := exists_greedy (r:=rule 67) (by decide)
  have hs : Stops 7 5 := by
    constructor
    · intro i hi
      rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide
    · decide
  have hc : (count 7 5).toNat = 6923127393 := by decide
  have h1 := exact_gap (q:=7) g (by decide) 5 hs.1
  have h2 := exact_preperiod (q:=7) g (by decide) 5 hs
  rw [hc,show Ternary.value 7 5 = 3306568082 by decide] at h1
  rw [hc] at h2
  exact ⟨a,g,h1,h2⟩

#print axioms example_71
