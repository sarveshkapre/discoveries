module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Order.Filter.AtTopBot.Archimedean

@[expose] public section

/-!
# Winning balanced districts

With two parties, the designated party wins if it wins more districts
than it loses. A tied district gives neither party a win. An odd number
of districts always achieves the minimum. An even number can tie that
minimum for exactly 43 electorate sizes. The comparison also gives the
product formula, the growth of the minimum and a near-product criterion
for its excess over the square-root lower bound.
-/

namespace LastEven
open Real Filter Topology

/-- Total voters and votes for the designated party in one district. -/
structure District where
  size : ℕ
  votes : ℕ

/-- A win contributes one, a defeat minus one and a tie zero. -/
def score (x : District) : ℤ :=
  if x.size < 2 * x.votes then 1 else if 2 * x.votes < x.size then -1 else 0

/-- The size is d or d + 1 and the designated party receives at most that many votes. -/
def admissible (d : ℕ) (x : District) : Prop :=
  d ≤ x.size ∧ x.size ≤ d + 1 ∧ x.votes ≤ x.size

/-- Some nonempty districts of sizes differing by at most one give a win on v votes out of n. -/
def feasible (n v : ℕ) : Prop :=
  ∃ (d : ℕ) (xs : List District), 1 ≤ d ∧ (∀ x ∈ xs, admissible d x) ∧
    (xs.map District.size).sum = n ∧ (xs.map District.votes).sum = v ∧
    0 < (xs.map score).sum

/-- Least number of votes needed to win with n voters, minimizing over all district counts. -/
noncomputable def a (n : ℕ) : ℕ := sInf {v | feasible n v}

/-- Some winning division attaining a n has an even number of districts. -/
def evenOptimum (n : ℕ) : Prop :=
  ∃ (d : ℕ) (xs : List District), 1 ≤ d ∧ (∀ x ∈ xs, admissible d x) ∧
    (xs.map District.size).sum = n ∧ (xs.map District.votes).sum = a n ∧
    0 < (xs.map score).sum ∧ Even xs.length

/-- A win on V votes with an odd number of districts. -/
def oddWin (n V : ℕ) : Prop :=
  ∃ (d : ℕ) (xs : List District), 1 ≤ d ∧ (∀ x ∈ xs, admissible d x) ∧
    (xs.map District.size).sum = n ∧ (xs.map District.votes).sum = V ∧
    0 < (xs.map score).sum ∧ ¬ Even xs.length

/-- The candidate price uv plus the positive part of n + u + 2v − 4uv, using natural subtraction. -/
def offer (n u v : ℕ) : ℕ := u*v + (n+u+2*v-4*u*v)

theorem attained {n : ℕ} (hn : 0 < n) : feasible n (a n) := by
  sorry

theorem all_product_minimum {n : ℕ} (hn : 1 ≤ n) :
    IsLeast {w | ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ w = offer n u v} (a n) := by
  sorry

theorem odd_optimum {n : ℕ} (hn : 1 ≤ n) : oddWin n (a n) := by
  sorry

theorem step_cost {n : ℕ} (hn : 1 ≤ n) :
    a n ≤ a (n+1) ∧ a (n+1) ≤ a n+1 := by
  sorry

theorem maximum : evenOptimum 342 ∧ ∀ n, evenOptimum n → n ≤ 342 := by
  sorry

theorem value_342 : a 342 = 95 := by
  sorry

theorem value_343 : a 343 = 95 := by
  sorry

theorem envelope {n : ℕ} (hn : 0 < n) :
    1 + √(2 * (n : ℝ) + 1) ≤ 4 * (a n : ℝ) - n := by
  sorry

theorem upper {n : ℕ} (hn : 131072 ≤ n) :
    4 * (a n : ℝ) - n ≤ √2 * √n + 11 + 16 * √(√n) := by
  sorry

theorem cost_limit :
    Tendsto (fun n => ((a n : ℝ) - (n : ℝ)/4) / √n) atTop (𝓝 (√2/4)) := by
  sorry

theorem sixth_root (N : ℕ) : ∃ n : ℕ, N < n ∧
    (n:ℝ)^(1/6:ℝ)/6 ≤ 4*(a n:ℝ) - n - 1 - Real.sqrt (2*(n:ℝ)+1) := by
  sorry

end LastEven

namespace LastEven.Fixed

/-- The proposed complete list of electorate sizes admitting an even optimum, in increasing order. -/
def listed : List ℕ := [2,3,5,6,8,9,11,12,14,15,18,20,21,28,33,34,35,40,41,42,54,55,
  56,62,63,75,76,77,88,99,130,131,132,164,165,206,207,208,209,210,300,341,342]

theorem count_even : {n : ℕ | evenOptimum n} = {n | n ∈ listed} ∧
    listed.Nodup ∧ listed.length = 43 := by
  sorry

end LastEven.Fixed

namespace LastEven.Products
open Real
noncomputable section

/-- The positive square root of the target 2n + 1. -/
def root (n : ℕ) : ℝ := √(2*(n:ℝ)+1)

/-- Surplus of four times the minimum over n + 1 + √(2n + 1). -/
def excess (n : ℕ) : ℝ := 4*(a n:ℝ) - n - 1 - root n

/-- Half the difference of the candidate factors 2u − 1 and 4v − 1. -/
def halfGap (u v : ℕ) : ℝ := (u:ℝ) - 2*v

/-- Signed difference between the product of the candidate factors and the target. -/
def miss (n u v : ℕ) : ℝ := (2*(u:ℝ)-1)*(4*(v:ℝ)-1)-(2*n+1)

/-- A positive pair has both a small absolute product error and a small squared half-gap at tolerance H. -/
def nearby (n : ℕ) (H : ℝ) : Prop :=
  ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ |miss n u v| ≤ 2*H ∧ halfGap u v ^ 2 ≤ 3*root n*H

theorem transfer {n : ℕ} (hn : 1 ≤ n) {H : ℝ} (hH : H ≤ root n) :
    (excess n ≤ H → nearby n H) ∧ (nearby n H → excess n ≤ 6*H) := by
  sorry

end

end LastEven.Products
