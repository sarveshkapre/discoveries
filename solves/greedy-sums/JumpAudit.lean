import JumpAutomatic
open Jump
#print Greedy
#print BinaryAutomatic
#check greedy_term
#check unique
#check Jump.sharp
#check Jump.pair_bound
#check Jump.automatic
#print axioms Jump.greedy_term
#print axioms Jump.unique
#print axioms Jump.trapped
#print axioms Jump.pair_bound
#print axioms Jump.sharp
#print axioms Jump.automatic

theorem universal (d : ℕ) (hd : 0 < d) :
    (∃! a, Greedy d a) ∧
    ∀ a, Greedy d a → BinaryAutomatic (deficit a) ∧
    (∀ n > 0, a n + deficit a n = (3*n-1)/2 ∧ deficit a n ≤ d/2) ∧
    deficit a (d+1) = d/2 ∧
    (∀ k > 0, 3*k ≤ a k + a (k+d) ∧ a k + a (k+d) < 3*k+d) := by
  refine ⟨⟨term d, greedy_term d, fun a ha => Jump.unique ha (greedy_term d)⟩, ?_⟩
  intro a ha
  have ht := Jump.sharp hd ha
  refine ⟨Jump.automatic hd ha, ?_, ?_, fun _ hk => Jump.pair_bound hd ha hk⟩
  · intro n hn
    have := ht.1 n hn
    unfold deficit
    omega
  · unfold deficit
    omega
#print axioms universal

example : ∀ a, Greedy 36 a → deficit a 37 = 18 :=
  fun a h => ((universal 36 (by decide)).2 a h).2.2.1
example : ∀ a, Greedy 1 a → ∀ n > 0, deficit a n = 0 := by
  intro a ha n hn
  have := (((universal 1 (by decide)).2 a ha).2.1 n hn).2
  omega
