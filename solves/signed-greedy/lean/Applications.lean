import Bounded
import Residue
import Survival

open Finset
namespace SignedGreedy

/-- For every sum-one pair with nonzero endpoints the run exists
and its gaps are eventually periodic, without any cutoff on the period. -/
theorem every_pair (u : ℤ) (hu : u ≠ 0) (hne : u ≠ 1) :
    ∃ a, Greedy (pair u hu) a ∧ PeriodicGaps a := by
  obtain ⟨a, g⟩ := exists_greedy (r := pair u hu) hne
  exact ⟨a, g, pair_periodic g (by omega)⟩

/-- Arbitrary width and arbitrary signs of the remaining coefficients. -/
theorem unit_last {r : Rule} {a : ℕ → ℤ} (g : Greedy r a)
    (hs : r.total = 1) (hu : r.u = 1 ∨ r.u = -1) : PeriodicGaps a := by
  apply periodic_of_pivot g hs (p := 0)
  refine ⟨r.width, ?_⟩
  intro i _ _
  rcases hu with h|h <;> simp [h]

/-- The family in Section 6.5, including the parameter 49. -/
def oddFamily (k : ℤ) : Rule :=
  ⟨2, fun j => if j = 0 then -k else k+2, -1, by decide, by decide⟩

theorem family_periodic (k : ℤ) :
    ∃ a, Greedy (oddFamily k) a ∧ PeriodicGaps a := by
  obtain ⟨a, g⟩ := exists_greedy (r := oddFamily k) (by simp [oddFamily])
  have sum : (oddFamily k).total = 1 := by
    simp [Rule.total, oddFamily, sum_range_succ]
  exact ⟨a, g, unit_last g sum (Or.inr rfl)⟩

/-- A three-term rule with a non-initial pivot. -/
def innerPivot : Rule := ⟨2, fun j => if j = 0 then 6 else -2, -3, by decide, by decide⟩

theorem inner_pivot_example : ∃ a, Greedy innerPivot a ∧ PeriodicGaps a := by
  obtain ⟨a, g⟩ := exists_greedy (r := innerPivot) (by decide)
  refine ⟨a, g, periodic_of_pivot g (by decide) (p := 1) ⟨by decide, ?_⟩⟩
  intro j hj ne
  change j < 2 at hj
  rw [show j = 0 by omega]
  decide

/-- The condition is sufficient. This sum-one example has no pivot. -/
def outside : Rule := ⟨2, fun _ => 2, -3, by decide, by decide⟩

theorem outside_check : outside.total = 1 ∧ ¬ ∃ p, Pivot outside p := by
  refine ⟨by decide, ?_⟩
  rintro ⟨p, _, h⟩
  by_cases hp : p = 0
  · exact (by decide : ¬ (-3 : ℤ) ∣ 2) (h 1 (by decide) (by omega))
  · exact (by decide : ¬ (-3 : ℤ) ∣ 2) (h 0 (by decide) (by omega))

/-- A terminating example verifies that survival is a real hypothesis. -/
def trap : Rule := ⟨2, fun j => if j = 0 then 2 else -1, 1, by decide, by decide⟩

theorem stops : ¬ ∃ a, Greedy trap a := by
  rintro ⟨a, g⟩
  have init := g.start
  have second : a 1 = 2 := by
    have s : a 0 < a 1 := g.step 0
    have : a 1 ≤ 2 := g.least 0 2 (by omega) (by
      unfold Rule.Allowed
      simp [trap])
    omega
  have self := ((g.ok 1).2 (by decide)).1
  simp [Rule.mark, trap, sum_range_succ, init, second] at self

end SignedGreedy
