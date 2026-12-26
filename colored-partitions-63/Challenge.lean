module

public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.RingTheory.Finiteness.Defs

@[expose] public section

namespace CompositePartitions

open PowerSeries

/-- The ordinary partition count for powers of the base. Delete one unit part,
or divide a partition with no unit parts by the base. -/
def uncolored (k : ℕ) (hk : 2 ≤ k) : ℕ → ℕ
  | 0 => 1
  | n + 1 => uncolored k hk n +
      if k ∣ n + 1 then uncolored k hk ((n + 1) / k) else 0
termination_by n => n
decreasing_by
  · omega
  · exact Nat.div_lt_self (by omega) (by omega)

/-- The generating function for copies of the unit part. -/
def geometric (R : Type*) [Semiring R] : PowerSeries R := mk (fun _ => 1)

/-- The ordinary partition generating function in the chosen coefficient ring. -/
def ordinary (R : Type*) [Semiring R] (k : ℕ) (hk : 2 ≤ k) : PowerSeries R :=
  mk (fun n => (uncolored k hk n : R))

/-- Size one has km colors and the larger sizes have (k-1)m colors. -/
noncomputable def sourceSeries (R : Type*) [Semiring R] (k : ℕ) (hk : 2 ≤ k) (m : ℕ) :
    PowerSeries R := geometric R ^ m * ordinary R k hk ^ ((k - 1) * m)

/-- Coefficient of the colored partition product at index n. -/
noncomputable def count (k : ℕ) (hk : 2 ≤ k) (m n : ℕ) : ℕ :=
  coeff n (sourceSeries ℕ k hk m)

/-- Finite alternating binomial sum testing a dilation at a given index. -/
def dilationTest (R : Type*) [CommRing R] (p m n : ℕ) : R :=
  ∑ j ∈ Finset.range (n + 1),
    (-1 : R) ^ j * (m.choose j : R) *
      ((p * (n - j) + (p * m - 1)).choose (p * m - 1) : R)

/-- A bounded prefix decides the full prime-power dilation congruence. -/
theorem primeDilation_congruence_iff_prefix (p m K : ℕ) [hp : Fact p.Prime] :
    (∀ n : ℕ, (count p hp.out.two_le m (p * n) : ZMod (p ^ K)) = count p hp.out.two_le m n) ↔
      ∀ n ≤ (p - 1) * (K - 1), (count p hp.out.two_le m (p * n) : ZMod (p ^ K)) =
        count p hp.out.two_le m n := by
  sorry

/-- For positive precision it suffices to test a residue of the color parameter. -/
theorem primeDilation_congruence_iff_colorResidue (p m K : ℕ) [hp : Fact p.Prime]
    (hK : 0 < K) :
    (∀ n > 0, (count p hp.out.two_le m (p * n) : ZMod (p ^ K)) = count p hp.out.two_le m n) ↔
      let a := m % p ^ (K - 1)
      a = 0 ∨ ∀ n > 0, n ≤ (p - 1) * (K - 1) → dilationTest (ZMod (p ^ K)) p a n = 0 := by
  sorry

/-- The printed exponent in Problem 6.3 yields a finite binomial criterion. -/
theorem ulasZmija_problem63 (p m k : ℕ) [hp : Fact p.Prime] (hm : 0 < m) :
    (∀ n > 0, (count p hp.out.two_le m (p * n) : ZMod (p ^ (padicValNat 2 m + k))) =
      count p hp.out.two_le m n) ↔
      ∀ n > 0, n ≤ (p - 1) * (padicValNat 2 m + k - 1) →
        dilationTest (ZMod (p ^ (padicValNat 2 m + k))) p m n = 0 := by
  sorry

/-- At p = 5 and m = 24 the printed precision with k = 5 fails. -/
theorem printedExponent_example_fails :
    ¬ ∀ n > 0, (count 5 (by decide) 24 (5 * n) : ZMod (5 ^ (padicValNat 2 24 + 5))) =
      count 5 (by decide) 24 n := by
  sorry

end CompositePartitions
