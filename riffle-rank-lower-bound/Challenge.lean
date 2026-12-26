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

namespace RiffleLower

open PEqualNP.RiffleRank

/-- Over any field, each admissible dyadic cut yields the stated rank lower bound. -/
theorem pair_dyadic {F : Type} [Field F] {n r j : ℕ}
    (dec : RiffleRankLe r (pairId (Fin n) F)) (hj : j+1 ≤ n) :
    3*n ≤ r + (j+1) + n/2^j := by
  sorry

/-- The deficit from three times the alphabet size is at most the binary logarithm plus two. -/
theorem pair_log_lower {F : Type} [Field F] {n r : ℕ}
    (dec : RiffleRankLe r (pairId (Fin n) F)) (hn : 0 < n) :
    3*n ≤ r + Nat.log 2 n + 2 := by
  sorry

/-- The resulting unconditional formal lower bound at alphabet size thirty-two is eighty-nine. -/
theorem pair_dyadic_32 {F : Type} [Field F] {r : ℕ}
    (dec : RiffleRankLe r (pairId (Fin 32) F)) : 89 ≤ r := by
  sorry

end RiffleLower

namespace RiffleLower

open PEqualNP.RiffleRank
open scoped BigOperators

/-- A common dictionary of r columns with k targets, each admitting a rank-one decoding of an identity of size n. -/
def Dictionary (F : Type) [Field F] (r k n : ℕ) : Prop :=
  ∃ (A : Fin r → Fin k → F) (C : Fin k → Fin n → Fin r → F)
      (D : Fin k → Fin r → Fin n → F), ∀ a b c d,
    ∑ i, C b c i * A i a * D b i d = if a = b ∧ c = d then 1 else 0

/-- Shortening to m coordinates yields the rank inequality for every field and every m from one through n. -/
theorem pair_lower_all_fields {F : Type} [Field F] {n r : ℕ}
    (dec : RiffleRankLe r (pairId (Fin n) F)) {m : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    m*(2*n) + (m+1)*(n-m) ≤ (m+1)*r := by
  sorry

/-- If 2n ≤ (m + 1)², the shortfall from 3n is at most 2m + 1. -/
theorem pair_lower_near_three {F : Type} [Field F] {n r m : ℕ}
    (dec : RiffleRankLe r (pairId (Fin n) F)) (hm : 0 < m) (hmn : m ≤ n)
    (cap : 2*n ≤ (m+1)^2) : 3*n + 1 ≤ r + 2*(m+1) := by
  sorry

/-- For j + 1 targets, the width is at least 2n − ⌊n / 2^j⌋. -/
theorem rectangular_dyadic {F : Type} [Field F] {n r j : ℕ}
    (h : Dictionary F r (j+1) n) : 2*n ≤ r + n/2^j := by
  sorry

/-- When the identity size is a multiple of two to the power j, the simplex construction attains the lower bound for j plus one targets. -/
theorem simplex_optimal (F : Type) [Field F] (j t : ℕ) :
    Dictionary F (t*(2^(j+1)-1)) (j+1) (t*2^j) ∧
    ∀ r, Dictionary F r (j+1) (t*2^j) → t*(2^(j+1)-1) ≤ r := by
  sorry

/-- The two-block rank on four symbols is exactly eight over every field in which two is nonzero. -/
theorem four_exact_of_two_ne_zero (F : Type) [Field F] (h2 : (2:F) ≠ 0) :
    RiffleRankLe 8 (pairId (Fin 4) F) ∧
    ∀ r, RiffleRankLe r (pairId (Fin 4) F) → 8 ≤ r := by
  sorry

end RiffleLower
