module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Ring.Periodic

@[expose] public section

namespace Cloitre

open Real

/-- The equation on OEIS A081097, with its positive solution index. -/
def IsTerm (m n : ℤ) : Prop :=
  0 < n ∧ m * n ^ 2 = n + ⌊(n : ℝ) * sqrt m * ⌊(n : ℝ) * sqrt m⌋⌋

/-- For every nonsquare parameter at least two, one sorted enumeration and period work for all affine recurrence orders at least two. -/
theorem periodic_all_orders {m : ℤ} (hm : 2 ≤ m) (hns : ¬ IsSquare m) :
    ∃ (L : ℕ) (a : ℕ → ℤ),
      0 < L ∧ StrictMono a ∧ (∀ n : ℤ, n ∈ Set.range a ↔ IsTerm m n) ∧
      ∀ order : ℕ, 2 ≤ order → ∃ b c d : ℕ → ℚ,
        Function.Periodic b L ∧ Function.Periodic c L ∧ Function.Periodic d L ∧
        ∀ k : ℕ, c k ≠ 0 ∧ (a (k + order) : ℚ) =
          b k * (a (k + order - 1) : ℚ) + c k * (a k : ℚ) + d k := by
  sorry

/-- In particular the recurrence can have order equal to the parameter, with a nonzero oldest coefficient. -/
theorem periodic_order_m {m : ℤ} (hm : 2 ≤ m) (hns : ¬ IsSquare m) :
    ∃ (L : ℕ) (a : ℕ → ℤ) (b c d : ℕ → ℚ),
      0 < L ∧ StrictMono a ∧ (∀ n : ℤ, n ∈ Set.range a ↔ IsTerm m n) ∧
      Function.Periodic b L ∧ Function.Periodic c L ∧ Function.Periodic d L ∧
      ∀ k : ℕ, c k ≠ 0 ∧ (a (k + m.toNat) : ℚ) =
        b k * (a (k + m.toNat - 1) : ℚ) + c k * (a k : ℚ) + d k := by
  sorry

end Cloitre
