module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Positivity
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic

@[expose] public section

open Filter Topology Finset

namespace A363170

/-! The powerful-number parametrization, count and limiting squarefree weights, and a weighted subset bound. The abundance density and numerical interval are not included. -/

def Powerful (n : ℕ) : Prop :=
  0 < n ∧ ∀ p ∈ n.primeFactors, 2 ≤ n.factorization p

noncomputable def powerfulCount (X : ℕ) : ℕ := by
  classical
  exact ((Finset.Icc 1 X).filter Powerful).card

noncomputable def baseWeight (b : ℕ) : ℝ :=
  if Squarefree b then 1 / Real.sqrt ((b : ℝ) ^ 3) else 0

theorem exists_square_cube {n : ℕ} (hn : Powerful n) :
    ∃ a b : ℕ, 0 < a ∧ Squarefree b ∧ n = a ^ 2 * b ^ 3 := by
  sorry

theorem square_cube_unique {a b c d : ℕ} (ha : 0 < a) (hc : 0 < c)
    (hb : Squarefree b) (hd : Squarefree d) (h : a ^ 2 * b ^ 3 = c ^ 2 * d ^ 3) :
    a = c ∧ b = d := by
  sorry

theorem powerfulCount_eq_sum (X : ℕ) :
    powerfulCount X =
      ∑ b ∈ (Finset.Icc 1 X).filter Squarefree, Nat.sqrt (X / b ^ 3) := by
  sorry

theorem powerfulCount_tendsto :
    Tendsto (fun X : ℕ => (powerfulCount X : ℝ) / Real.sqrt (X : ℝ))
      atTop (𝓝 (∑' b, baseWeight b)) := by
  sorry

theorem squarefree_factor_tendsto (b : ℕ) :
    Tendsto (fun X : ℕ =>
      (if Squarefree b then (Nat.sqrt (X / b ^ 3) : ℝ) else 0) / (powerfulCount X : ℝ))
      atTop (𝓝 (baseWeight b / (∑' c, baseWeight c))) := by
  sorry

theorem weighted_subset_window_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι → ℝ) (width lower : ℝ)
    (hwidth : 0 ≤ width) (hw : ∀ i, width ≤ w i) :
    ((Finset.univ.powerset).filter
      (fun s : Finset ι => lower ≤ ∑ i ∈ s, w i ∧ (∑ i ∈ s, w i) < lower + width)).card ≤
      (Fintype.card ι).choose (Fintype.card ι / 2) := by
  sorry

end A363170
