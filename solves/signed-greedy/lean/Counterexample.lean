import Jump

namespace SignedGreedy.Six
variable {a : ℕ → ℤ}

/-- The paper uses a one-based index N. Here a (N-1) is term N. -/
theorem exact_jumps (g : Greedy rule a) (j : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧
      4*(N:ℤ) = 4*213 + 375*((5:ℤ)^j-1) + 16*j ∧
      a (N-1) = 250*(5:ℤ)^j+250-2*j ∧ gap a (N-2) = 50*5^j := by
  obtain ⟨n,idx,w,_⟩ := stages g j
  unfold Start at w
  refine ⟨n+5,by omega,by omega,w.h4,?_⟩
  change a (n+4) - a (n+3) = _
  rw [w.h4,w.h3]
  omega

theorem unbounded (g : Greedy rule a) (B : ℤ) : ∃ i, B < gap a i := by
  have grow (j : ℕ) : (j:ℤ) < (5:ℤ)^j := by
    induction j with
    | zero => decide
    | succ j ih => rw [pow_succ,Nat.cast_succ]; omega
  obtain ⟨N,_,_,_,jump⟩ := exact_jumps g B.toNat
  exact ⟨N-2,by rw [jump]; have := grow B.toNat; omega⟩

theorem bounded_if_periodic (hp : PeriodicGaps a) :
    ∃ B : ℤ, ∀ i, gap a i ≤ B := by
  obtain ⟨N,p,pos,rep⟩ := hp
  have finite (m : ℕ) : ∃ B : ℤ, ∀ i < m, gap a i ≤ B := by
    induction m with
    | zero => exact ⟨0,by intros; omega⟩
    | succ m ih =>
      obtain ⟨B,h⟩ := ih
      refine ⟨max B (gap a m),?_⟩
      intro i hi
      rcases Nat.lt_or_ge i m with lt|ge
      · exact (h i lt).trans (le_max_left _ _)
      · rw [show i=m by omega]; exact le_max_right _ _
  obtain ⟨B,h⟩ := finite (N+p)
  refine ⟨B,fun i => ?_⟩
  induction i using Nat.strong_induction_on with
  | h i ih =>
    rcases Nat.lt_or_ge i (N+p) with lt|ge
    · exact h i lt
    · have e := rep (i-p) (by omega)
      rw [Nat.sub_add_cancel (by omega : p ≤ i)] at e
      rw [e]
      exact ih _ (by omega)

theorem not_periodic (g : Greedy rule a) : ¬ PeriodicGaps a := by
  intro hp
  obtain ⟨B,h⟩ := bounded_if_periodic hp
  obtain ⟨i,hi⟩ := unbounded g B
  exact (not_lt_of_ge (h i)) hi

/-- Existence is part of the result. No survival premise is left over. -/
theorem counterexample :
    rule.c 0 ≠ 0 ∧ rule.total = 1 ∧
    ∃ a, Greedy rule a ∧ (∀ B : ℤ, ∃ i, B < gap a i) ∧ ¬ PeriodicGaps a := by
  obtain ⟨a,g⟩ := exists_greedy (r := rule) (by decide)
  exact ⟨by decide,sum_one,a,g,unbounded g,not_periodic g⟩

/-- A surviving sum-one rule need not have eventually periodic gaps.
Nonzero final coefficient and positive width are built into Rule. -/
theorem conjecture120_false :
    ¬ (∀ r : Rule, r.c 0 ≠ 0 → r.total = 1 →
      ∀ a : ℕ → ℤ, Greedy r a → PeriodicGaps a) := by
  obtain ⟨first,total,a,g,_,never⟩ := counterexample
  exact fun claim => never (claim rule first total a g)

end SignedGreedy.Six
