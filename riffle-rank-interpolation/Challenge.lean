module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.CharZero.Defs

@[expose] public section

namespace PEqualNP.RiffleRank

/-- `f` is riffle-basic (two blocks): `f a b c d = A a * C b c * D b d` for some functions
`A` of `a`, `C` of `(b, c)` and `D` of `(b, d)`. -/
def IsRiffleBasic {X F : Type} [Mul F] (f : X → X → X → X → F) : Prop :=
  ∃ (A : X → F) (C D : X → X → F), ∀ a b c d : X, f a b c d = A a * C b c * D b d

/-- `f` is a sum of `r` riffle-basic functions: its riffle rank is at most `r`. -/
def RiffleRankLe {X F : Type} [Mul F] [AddCommMonoid F] (r : ℕ) (f : X → X → X → X → F) : Prop :=
  ∃ g : Fin r → X → X → X → X → F, (∀ i, IsRiffleBasic (g i)) ∧
    ∀ a b c d : X, f a b c d = ∑ i, g i a b c d

/-- The function `[a = b] * [c = d]`: one when `a = b` and `c = d`, zero otherwise. -/
def pairId (X F : Type) [DecidableEq X] [Zero F] [One F] : X → X → X → X → F :=
  fun a b c d => if a = b ∧ c = d then 1 else 0

end PEqualNP.RiffleRank

namespace PackedRiffle

open PEqualNP.RiffleRank

/-- Packed interpolation gives an explicit width whenever the alphabet embeds in a box of side s and dimension t. -/
theorem pair_bound (F : Type) [Field F] [CharZero F] (n s t : ℕ) (h : n ≤ s^t) :
    RiffleRankLe ((t*(s-1)+1) * (2*(s-1)+1)^t) (pairId (Fin n) F) := by
  sorry

/-- The integer-power estimate gives exponent at most 1+1/d in characteristic zero for every positive integer d. -/
theorem pair_exponent_one (F : Type) [Field F] [CharZero F] (d : ℕ) (hd : 0 < d) :
    ∃ K : ℕ, ∀ n : ℕ, 2 ≤ n → ∃ r : ℕ, RiffleRankLe r (pairId (Fin n) F) ∧
      r^d ≤ K * n^(d+1) := by
  sorry

end PackedRiffle
