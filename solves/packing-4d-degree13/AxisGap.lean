import AxisGaussian
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A quantitative obstruction for all axis Gram blocks of size 13.
The input in the last theorem is the inequality on the retained shells
deduced from Poisson summation, signs and the shell counts in the paper. -/
namespace LatticeBound
open Finset Real
noncomputable section

def poly (a : Node → ℝ) (x : ℝ) : ℝ := ∑ i : Node, a i * x ^ i.val

lemma interpolate (a : Node → ℝ) :
    (∑ i : Node, (coefficient i:ℝ) * poly a (shell i)) = poly a 0 := by
  have mm (j : Node) : (∑ i : Node, (coefficient i:ℝ) * (shell i:ℝ) ^ j.val) =
      (0:ℝ) ^ j.val := by exact_mod_cast moments j
  unfold poly
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp_rw [mul_left_comm (a := (_:ℝ)) (b := a j)]
  rw [← Finset.mul_sum, mm]

theorem one_square (a : Node → ℝ) :
    poly a 0 ^ 2 ≤ (cap:ℝ) * ∑ i : Node, weight i * poly a (shell i) ^ 2 := by
  have ss : (∑ i : Node, (coefficient i:ℝ) ^ 2 * (den i:ℝ)) = (cap:ℝ) := by
    exact_mod_cast LatticeBound.size
  rw [← interpolate a, ← ss]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · intro i _
    positivity
  · intro i _
    unfold weight
    positivity
  · intro i _
    have hn : (0:ℝ) < den i := by exact_mod_cast (scaled i).1
    have h := (div_le_iff₀ hn).mp (weight_floor i)
    calc
      _ = ((coefficient i:ℝ) * poly a (shell i))^2 * 1 := by ring
      _ ≤ ((coefficient i:ℝ) * poly a (shell i))^2 * (weight i * (den i:ℝ)) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by ring

variable {ι : Type*} [Fintype ι]

def axis (p : ι → Node → ℝ) (x : ℝ) : ℝ := ∑ j : ι, poly (p j) x ^ 2

theorem axis_floor (p : ι → Node → ℝ) :
    axis p 0 ≤ (cap:ℝ) * ∑ i : Node, weight i * axis p (shell i) := by
  unfold axis
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := (univ : Finset Node))]
  exact Finset.sum_le_sum (fun j _ => by simpa only [Finset.mul_sum] using one_square (p j))

theorem positive_gap (p : ι → Node → ℝ)
    (poisson : (∑ i : Node, weight i * axis p (shell i)) ≤ axis p 0 - 4) :
    4 + (2:ℝ)/10^19 < axis p 0 := by
  have h := (axis_floor p).trans
    (mul_le_mul_of_nonneg_left poisson (by positivity : (0:ℝ) ≤ cap))
  unfold cap at h
  norm_num at h ⊢
  linarith

#print axioms positive_gap
end
end LatticeBound
