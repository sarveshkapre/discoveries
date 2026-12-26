module

public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

namespace BinaryDilation

open PowerSeries
abbrev Series := PowerSeries ℤ

/-- Ordinary binary partitions by removing a unit part or halving every part. -/
def binary : ℕ → ℤ
  | 0 => 1
  | n + 1 => binary n + if 2 ∣ n + 1 then binary ((n + 1) / 2) else 0
termination_by n => n

/-- Generating function for ordinary binary partitions. -/
noncomputable def B : Series := mk binary

/-- One additional color for unit parts. -/
noncomputable def Y : Series := mk fun _ => 1

end BinaryDilation

namespace BinaryDilation.WeakSection

/-- There are twice as many colors for unit parts as for each larger size. -/
noncomputable def colored (c : ℕ) : Series := B^c*Y^c

/-- The coefficient at index n with color parameter c. -/
noncomputable def ccount (c n : ℕ) : ℤ := PowerSeries.coeff n (colored c)

end BinaryDilation.WeakSection

namespace BinaryDilation.UlasZmija61

open BinaryDilation.WeakSection

/-- At color parameter fifteen, the difference gains an extra factor of two. -/
theorem stronger_divisibility (n : ℕ) :
    (2 : ℤ)^(7 + padicValNat 2 n) ∣ ccount 15 (4*n) - ccount 15 n := by
  sorry

/-- The proposed infinitely many sharp values cannot exist for every parameter of the form 4k+3. -/
theorem conjecture_6_1_sharpness_false :
    ¬ ∀ k : ℕ, Set.Infinite
      {n : ℕ | 0 < n ∧ padicValInt 2 (ccount (4*k+3) (4*n) - ccount (4*k+3) n) =
        padicValNat 2 n + 6} := by
  sorry

end BinaryDilation.UlasZmija61
