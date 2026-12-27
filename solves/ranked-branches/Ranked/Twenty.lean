import Ranked.Deletion
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Twenty children suffice

The response inequality telescopes across ranks. Cauchy–Schwarz turns
the resulting weighted linear sum into the collision sum for independent
trees. A bound of two on the last boundary term is already enough.
-/

noncomputable section
open Real MeasureTheory Finset
namespace Ranked

/-- Keep the first twenty children of each split. -/
abbrev Width := Fin 20

/-- Expected sum of the products of the discounted masses in two
independent splits when both lists are put in rank order. -/
def gain (ν : Measure Row) := ∑ i : Width, coeff ν i ^ 2

namespace Deletion
variable {ν : Measure Row} (D : Deletion ν) [IsProbabilityMeasure ν]

include D in
theorem telescope (n : ℕ) :
    test 1 - ratio^n * edge ν n ≤ ∑ i ∈ range n, ratio^i * coeff ν i := by
  induction n with
  | zero =>
    have e : edge ν 0 = test 1 := by simp [edge, upper]
    simp [e]
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left (D.rank_le n) (pow_nonneg ratio_pos.le n)
    rw [sum_range_succ, pow_succ]
    linarith only [h, ih]

include D in
theorem twenty : 1 + 1/1000 < gain ν := by
  let A := ∑ i ∈ range 20, ratio^i * coeff ν i
  let B := ∑ i ∈ range 20, (ratio^i)^2
  have lb : test 1 - ratio^20 * 2 ≤ A := by
    exact le_trans (sub_le_sub_left
      (mul_le_mul_of_nonneg_left (D.edge_le 20) (pow_nonneg ratio_pos.le _)) _)
      (D.telescope 20)
  have gt : 1 + (1:ℝ)/1000 < (1-ratio^2)*(test 1 - ratio^20*2)^2 := by
    norm_num [ratio, test, Q]
  have a : 0 ≤ test 1 - ratio^20*2 := by norm_num [ratio, test, Q]
  have b : 0 ≤ 1-ratio^2 := by norm_num [ratio]
  have geom (n : ℕ) :
      (1-ratio^2) * (∑ i ∈ range n, (ratio^i)^2) = 1 - (ratio^n)^2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring
  have c : (1-ratio^2)*B ≤ 1 := (geom 20).le.trans (sub_le_self _ (sq_nonneg _))
  have pos : 0 ≤ gain ν := sum_nonneg fun _ _ => sq_nonneg _
  have cs : A^2 ≤ B*gain ν := by
    rw [gain, Fin.sum_univ_eq_sum_range (fun i => coeff ν i ^ 2)]
    exact sum_mul_sq_le_sq_mul_sq (range 20) (fun i => ratio^i) (coeff ν)
  refine gt.trans_le ((mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ a lb 2).trans cs) b).trans ?_)
  rw [← mul_assoc]
  exact mul_le_of_le_one_left pos c

end Deletion
end Ranked
