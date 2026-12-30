import Applications
import EvenList
import QuetPrecision

/-!
Examples for readers of the three papers. These are downstream uses
of the public theorems. No kernel shortcut or additional assumption is
needed for the two square examples.
-/

namespace Examples

open LastEven

theorem neighboring_electorates :
    ¬ evenOptimum 340 ∧ evenOptimum 341 ∧ evenOptimum 342 ∧ ¬ evenOptimum 343 := by
  simp only [Fixed.classification]
  decide +kernel

theorem opening_example :
    Fixed.win 342 36 95 ∧ Fixed.win 342 37 95 ∧ Fixed.win 343 37 95 := by
  have h (n k : ℕ) (hk : 1 ≤ k) (hn : k ≤ n) (hv : Fixed.cost n k = 95) :
      Fixed.win n k 95 := hv ▸ (Fixed.minimum hk hn).1
  exact ⟨h _ _ (by decide) (by decide) (by decide),
    h _ _ (by decide) (by decide) (by decide), h _ _ (by decide) (by decide) (by decide)⟩

open SquareLists.ContinuousPacking

theorem five_fit : fitsUnit (fun _ : Fin 5 => (1:ℝ)/3) := by
  rw [criterion (fun _ _ _ => le_rfl) (fun _ => by norm_num) (by norm_num)]
  norm_num [test,List.ofFn_succ]
  intros
  linarith

theorem five_fail : ¬ fitsUnit (fun _ : Fin 5 => (167:ℝ)/500) := by
  rw [criterion (fun _ _ _ => le_rfl) (fun _ => by norm_num) (by norm_num)]
  norm_num [test,List.ofFn_succ]

open Quet Filter Topology

/-- A finite expansion at a variable evaluation depth, and the transition
when one fewer power is used at the boundary. -/
theorem two_regimes {b : ℕ → ℕ} (h : FollowsRule b) :
    Tendsto (fun n => (Cut.estimate n (fun _ => Cut.budget n) - b n)/n) atTop (𝓝 0) ∧
    (∀ r : ℕ, 1 ≤ r → Cut.budget (Cut.edge r) = r+1) ∧
    Tendsto (fun r => Cut.after b (Cut.edge r) r) atTop (𝓝 Cut.amplitude) ∧
    0 < Cut.amplitude :=
  ⟨Cut.finite_expansion h (fun n _ => Cut.budget n),
    fun _ hr => Cut.edge_budget hr,Cut.edge_limit h,Cut.amplitude_pos⟩

theorem closed_start {b : ℕ → ℕ} (h : FollowsRule b) :
    b 1 = 1 ∧ b 95 = 4118 ∧ Cut.budget (10^100) = 5 :=
  ⟨h.1,Fast.worked_example h,Cut.five_terms⟩

/-- Start with the literal first value and maximum rule. This client spells
out the exponent, finite sum, next term and the small relative error. -/
theorem from_recurrence {b : ℕ → ℕ} (first : b 1 = 1)
    (step' : ∀ n : ℕ, 1 ≤ n → ∃ m, IsGreatest {v | ∃ j : ℕ, 1 ≤ j ∧ v = b j ∧ v ≤ n} m ∧
      b (n+1) = b n + m) (r : ℕ) :
    Tendsto (fun n : ℕ => ((n:ℝ)^2/2 - b n -
      ∑ i ∈ Finset.range r, coeff i * (n:ℝ)^((1:ℝ)+(1/2:ℝ)^(i+1))) /
        (n:ℝ)^((1:ℝ)+(1/2:ℝ)^(r+1))) atTop (𝓝 (coeff r)) ∧
    0 < (-1:ℝ)^r * coeff r ∧
    (∀ n : ℕ, Summable (fun i => |coeff i * (n:ℝ)^((1:ℝ)+(1/2:ℝ)^(i+1))|)) ∧
    Tendsto (fun n => (Cut.estimate n (fun _ => 4) - b n)/n) atTop (𝓝 0) := by
  have h : FollowsRule b := ⟨first,step'⟩
  obtain ⟨depth,hs,_⟩ := Quet.complete h
  exact ⟨(depth r).1,(depth r).2,hs,Cut.finite_expansion h (fun _ _ => 4)⟩

/-- Use the original sequence. Test a negative target and a zero target
in the intermediate case, then remove a second power. -/
theorem lost_power :
    (∃ l : ℕ → ℕ, StrictMono l ∧ Tendsto
      (fun i => Cut.residual Quet.a (2^(l i)) (Cut.budget (2^(l i))-1))
        atTop (𝓝 (-3:ℝ))) ∧
    (∃ l : ℕ → ℕ, StrictMono l ∧ Tendsto
      (fun i => Cut.residual Quet.a (2^(l i)) (Cut.budget (2^(l i))-1))
        atTop (𝓝 (0:ℝ))) ∧
    Tendsto (fun n => |Cut.residual Quet.a n (Cut.budget n-2)|) atTop atTop := by
  obtain ⟨_,hf,ht⟩ := Cut.trichotomy satisfies_rule
  exact ⟨hf (-3), hf 0, ht⟩

#print axioms neighboring_electorates
#print axioms opening_example
#print axioms five_fit
#print axioms five_fail
#print axioms two_regimes
#print axioms closed_start
#print axioms from_recurrence
#print axioms lost_power

end Examples
