module

public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.RingTheory.PowerSeries.PiTopology
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Tactic

@[expose] public section

namespace BinaryDilation

open PowerSeries
abbrev Series := PowerSeries ℤ

/-- The geometric series encoding one color for unit parts. -/
noncomputable def Y : Series := mk fun _ => 1

end BinaryDilation

namespace PrimeSection

open BinaryDilation (Series Y)
open PowerSeries Finset Filter
open scoped PowerSeries.WithPiTopology Topology

/-- The factor coming from parts of size p^i, with p-1 colors. -/
noncomputable def part {p : ℕ} (hp : 1 < p) (i : ℕ) : Series :=
  expand (p^i) (pow_ne_zero _ (Nat.ne_of_gt (Nat.lt_trans Nat.zero_lt_one hp))) (Y^(p-1))

/-- This is the source generating function for m=1. -/
noncomputable def generating {p : ℕ} (hp : 1 < p) : Series :=
  Y * ∏' i : ℕ, part hp i

end PrimeSection

namespace BinaryDilation.UlasZmija62

open PowerSeries PrimeSection

/-- The source p-ary coefficient with m colors. -/
noncomputable def dcount {p : ℕ} (hp : p.Prime) (m n : ℕ) : ℤ :=
  coeff n ((generating hp.one_lt)^m)

/-- The proposed valuation formula fails even after excluding color parameters congruent to minus one. -/
theorem conjecture_6_2_false :
    ¬ ∀ (p : ℕ) (hp : p.Prime) (m n : ℕ), 3 ≤ p → 0 < m → 0 < n →
      m % p ≠ p - 1 →
      padicValInt p (dcount hp m (p^2*n) - dcount hp m n) =
        padicValNat p n + 2*padicValNat p m + 3 - (if p = 3 then 1 else 0) := by
  sorry

end BinaryDilation.UlasZmija62
