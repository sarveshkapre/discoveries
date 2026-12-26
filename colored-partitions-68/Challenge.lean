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

/-- The span over the integers of all sections of an integer sequence in base k. -/
def integerKernelSpan (k : ℕ) (f : ℕ → ℤ) : Submodule ℤ (ℕ → ℤ) :=
  Submodule.span ℤ {g | ∃ l r : ℕ, r < k ^ l ∧ g = fun n => f (k ^ l * n + r)}

/-- At base six and parameter one, the exponents of six dividing the counts are unbounded. -/
theorem baseSixOne_valuation_unbounded (r : ℕ) :
    ∃ n > 0, r ≤ padicValNat 6 (count 6 (Nat.le_add_right 2 4) 1 n) := by
  sorry

/-- The integer span of the base-six kernel of these exponents is not finitely generated. -/
theorem baseSixOne_valuation_not_regular :
    ¬ (integerKernelSpan 6 (fun n =>
      (padicValNat 6 (count 6 (Nat.le_add_right 2 4) 1 n) : ℤ))).FG := by
  sorry

end CompositePartitions
