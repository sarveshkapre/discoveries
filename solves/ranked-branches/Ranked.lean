import Ranked.Sampling
import Ranked.Vertices

/-!
# Common subtrees of independent uniform recursive trees

`Parents n` describes n nonroot vertices. A uniform parent array picks
the parent of vertex i+1 independently and uniformly from 0 through i.
The probability in `main` is the fraction of ordered pairs of arrays.
Its conclusion has no probabilistic or numerical assumptions.
-/

noncomputable section
open Filter
open scoped Topology
namespace Ranked

/-- The proportion of pairs with no common rooted subtree on at least
N^(23/25) vertices tends to zero. Here N = n+1. -/
theorem main :
    Tendsto (fun n : ℕ => fraction n (((n+1:ℕ):ℝ)^(23/25:ℝ))) atTop (𝓝 0) :=
  Sample.split_law.uniform_attachment Sample.routing pd_ewens Sample.independent

theorem fraction_mono (n : ℕ) : Monotone (fraction n) := by
  intro x y h
  have a : failures n x ⊆ failures n y := by
    intro c hc
    rw [failure_iff] at hc ⊢
    rintro ⟨S, closed, b, p, q⟩
    exact hc ⟨S,closed,h.trans b,p,q⟩
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card a))
    (Nat.cast_nonneg _)

/-- The earlier question asked for exponent 9/10. -/
theorem nine_tenths :
    Tendsto (fun n : ℕ => fraction n (((n+1:ℕ):ℝ)^(9/10:ℝ))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds main
    (fun n => by unfold fraction; positivity) (fun n => fraction_mono n ?_)
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

/-- Bad ordered pairs, counted directly using the maximum over vertex subsets.
The denominator is the square of the number of possible parent arrays. -/
def below (n : ℕ) (t : ℝ) : ℝ :=
  ((Finset.univ.filter (fun c : Pair n =>
    (maximumRooted c.1 c.2:ℝ) < ((n+1:ℕ):ℝ)^t)).card:ℝ) / (n.factorial:ℝ)^2

theorem below_le (n : ℕ) (t : ℝ) : below n t ≤ fraction n (((n+1:ℕ):ℝ)^t) := by
  rw [below, fraction, Fintype.card_prod, parents_card, Nat.cast_mul, sq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  refine Finset.card_le_card fun c hc => (failure_iff c _).mpr fun h => ?_
  exact (Finset.mem_filter.mp hc).2.not_ge (h.le (by positivity))

/-- A version stated entirely in terms of the original vertex labels,
the two parent maps and the maximum size of a common rooted subtree. -/
theorem uniform_tree_lower {t : ℝ} (ht : t ≤ 23/25) :
    Tendsto (fun n : ℕ => below n t) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds main
    (fun n => by unfold below; positivity) (fun n => (below_le n t).trans (fraction_mono n ?_))
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ht

end Ranked
