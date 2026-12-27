import Mathlib.Algebra.Order.Ring.Abs
import Rule

open Finset
namespace SignedGreedy

namespace Rule

/-- A positive integer bounding the total absolute coefficient mass. -/
def weight (r : Rule) : ℤ := 1 + ∑ j ∈ range r.h, |r.c j|

theorem weight_pos (r : Rule) : 0 < r.weight := by
  have h : 0 ≤ ∑ j ∈ range r.h, |r.c j| := sum_nonneg fun _ _ => abs_nonneg _
  unfold weight; omega

variable {r : Rule} {a : ℕ → ℤ}

/-- Measure the error at the final entry. The last coefficient cancels. -/
theorem deviation (g : Greedy r a) (i : ℕ) (x : ℤ) (hi : a i ≤ x)
    (hx : ∀ j < r.h, a (i+j) ≤ x) :
    |r.mark a i x - r.total*x| ≤ r.weight * (x-a i) := by
  have eq : r.mark a i x - r.total*x =
      ∑ j ∈ range r.h, r.c j * (a (i+j) - x) := by
    unfold mark total
    simp only [add_mul, sum_mul, mul_sub, sum_sub_distrib]
    ring
  rw [eq]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ range r.h, |r.c j| * (x-a i) := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have := hx j (mem_range.mp hj)
      have := g.mono.monotone (show i ≤ i+j by omega)
      rw [abs_le]; omega
    _ ≤ r.weight * (x-a i) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (by unfold weight; omega) (by omega)

/-- Measure the error at the starting entry. -/
theorem old_deviation (g : Greedy r a) (i : ℕ) (hs : 1 ≤ r.total) :
    |r.old a i - r.total*a i| ≤ (r.weight+r.total) * (a (i+r.h)-a i) := by
  have hi := g.mono.monotone (show i ≤ i+r.h by omega)
  have h := deviation g i (a (i+r.h)) hi fun j hj =>
    g.mono.monotone (by omega)
  have nz := Int.mul_nonneg (show 0 ≤ r.total by omega) (sub_nonneg.mpr hi)
  rw [abs_le] at h
  unfold old
  rw [abs_le]
  constructor <;> linarith

end Rule

end SignedGreedy
