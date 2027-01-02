import Mathlib.Tactic

/-! # Splitting an affine function at prescribed points

The paper chooses a distinguished missing participant. All the other summands
vanish at that participant's label. The online and offline constructions both
use this same identity via Slope.balance.
-/
namespace OnlineSharing
open Finset
variable {ι F : Type} [DecidableEq ι] [Field F]

/-- The affine function through the prescribed value at each label may be
split as a sum of one line per label. Each line by itself agrees with the
original function at its own label. An empty set would not suffice. -/
theorem split_affine {z : ι → F} (hz : Function.Injective z)
    {U : Finset ι} (hU : U.Nonempty) (a b : F) :
    ∃ y : ι → F, (∑ i ∈ U, y i) = b ∧
      ∀ x : F, ∑ i ∈ U, (a + z i * b + (x - z i) * y i) = a + x * b := by
  obtain ⟨r, hr⟩ := hU
  let t (i : ι) := (a + z i * b) / (z i - z r)
  let y (i : ι) := if i = r then b - ∑ j ∈ U.erase r, t j else t i
  have slopes : (∑ i ∈ U, y i) = b := by
    rw [← add_sum_erase U y hr]
    have others : ∑ i ∈ U.erase r, y i = ∑ i ∈ U.erase r, t i :=
      sum_congr rfl fun i hi ↦ if_neg (mem_erase.mp hi).1
    rw [others]
    simp [y]
  refine ⟨y, slopes, fun x ↦ ?_⟩
  have at_r : (∑ i ∈ U, (a + z i * b + (z r - z i) * y i)) = a + z r * b := by
    rw [sum_eq_single_of_mem r hr]
    · simp
    intro i _ ne
    have diff : z i - z r ≠ 0 := sub_ne_zero.mpr (hz.ne ne)
    rw [show y i = t i from if_neg ne, show z r - z i = -(z i - z r) by ring,
      neg_mul, show (z i - z r) * t i = a + z i * b from mul_div_cancel₀ _ diff]
    exact add_neg_cancel _
  calc
    _ = ∑ i ∈ U, ((a + z i * b + (z r - z i) * y i) + (x - z r) * y i) :=
      sum_congr rfl fun i _ ↦ by ring
    _ = a + x * b := by rw [sum_add_distrib, ← mul_sum, at_r, slopes]; ring

end OnlineSharing
