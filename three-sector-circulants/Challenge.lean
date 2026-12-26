module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Ring.Abs

@[expose] public section

namespace ThreeQuarter

/-- The step budget uses the sum of absolute coefficients and excludes the open negative quadrant. -/
def InBall (k x y : ℤ) : Prop :=
  |x|+|y| ≤ k ∧ (0 ≤ x ∨ 0 ≤ y)

/-- Every residue has a representative in the three-sector ball. -/
def Covers (m : ℕ) (a b k : ℤ) : Prop :=
  ∀ z : ZMod m, ∃ x y : ℤ, InBall k x y ∧ ((x*a+y*b : ℤ) : ZMod m) = z

/-- The radius is the least covering budget. -/
def ExactRadius (m : ℕ) (a b k : ℤ) : Prop :=
  Covers m a b k ∧ ¬ Covers m a b (k-1)

/-- The signed representative of the second generator. -/
def familyJump (k : ℕ) : ℤ := -((k : ℤ) + 2*(k/4 : ℕ) + 2)

/-- The two generators are distinct positive residues below the order. -/
def ValidSteps (m : ℕ) (a b : ℤ) : Prop :=
  1 ≤ a ∧ a < m ∧ 1 ≤ b ∧ b < m ∧ a ≠ b

/-- The two proposed families for positive even radii and their sharp bounds. -/
def Conjecture23 : Prop :=
  (∀ s : ℕ, 1 ≤ s →
    let m := 18*s^2+11*s+1
    let b := 18*(s:ℤ)^2+5*s-1
    ValidSteps m 1 b ∧ ExactRadius m 1 b (4*(s:ℤ)) ∧
      ∀ n : ℕ, 0 < n → ∀ a b : ℤ, Covers n a b (4*(s:ℤ)) → n ≤ m) ∧
  (∀ s : ℕ,
    let m := 18*s^2+29*s+11
    let b := 18*(s:ℤ)^2+23*s+7
    ValidSteps m 1 b ∧ ExactRadius m 1 b (4*(s:ℤ)+2) ∧
      ∀ n : ℕ, 0 < n → ∀ a b : ℤ, Covers n a b (4*(s:ℤ)+2) → n ≤ m)

/-- The explicit steps realize the maximum order at every positive radius. -/
theorem exact_maximum_all (k : ℕ) (hk : 0 < k) :
    let m : ℕ := (9*k^2+22*k+9)/8
    let b := (m:ℤ)+familyJump k
    ValidSteps m 1 b ∧ ExactRadius m 1 b k ∧
      ∀ n : ℕ, 0 < n → ∀ a b : ℤ, Covers n a b k → n ≤ m := by
  sorry

/-- Both even-radius families of Dalfó, Fiol and Reyes attain the upper bound. -/
theorem conjecture_2_3 : Conjecture23 := by
  sorry

end ThreeQuarter
