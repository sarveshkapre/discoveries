import Variation.CutLaw

/-!
# One marked branch per tree

Conditioning on both sizes leaves four independent trees. We will
use this order of integration to take moments and to combine several
independent opportunities for a large match.
-/

noncomputable section
namespace Variation
open Variation.Tree Finset

/-- Arguments are the two branches, then their two remainders. -/
def both (f : Tree → Tree → Tree → Tree → ℝ) (t u : Tree) :=
  marked (fun x a => marked (fun y b => f x y a b) u) t

theorem mean_marked (m : ℕ) (t : Tree) (f : Tree → Tree → Tree → ℝ) :
    mean m (fun u => marked (fun x a => f x a u) t) =
      marked (fun x a => mean m (f x a)) t := by
  simp only [marked, mean.commute]

theorem double_cut (n m : ℕ) (f : Tree → Tree → Tree → Tree → ℝ) :
    pair n m (both f) = ∑ i ∈ Ico 1 n, (∑ j ∈ Ico 1 m,
      pair i j (fun x y => pair (n-i) (m-j) (f x y)) / j) / i := by
  have h (t : Tree) :
      mean m (both f t) = marked
        (fun x a => ∑ j ∈ Ico 1 m, pair j (m-j) (fun y b => f x y a b) / j) t := by
    unfold both
    rw [mean_marked m t (fun x a u => marked (fun y b => f x y a b) u)]
    simp_rw [cut_law]
  unfold pair
  simp_rw [h]
  rw [cut_law]
  simp only [pair,mean.sum,mean.div]
  refine sum_congr rfl fun i _ => ?_
  congr 1
  refine sum_congr rfl fun j _ => ?_
  congr 1
  exact mean.cong fun x _ => mean.swap (n-i) j (fun a y => mean (m-j) (f x y a))

theorem pair_prod (n m : ℕ) (f : Tree → Tree → ℝ) (a : ℝ) :
    pair n m (fun t u => f t u * a) = pair n m f * a := by
  simp only [pair,mean.mul_right]

theorem cut_product (n m : ℕ) (f g : Tree → Tree → ℝ) :
    pair n m (both fun x y a b => f x y * g a b) =
      ∑ i ∈ Ico 1 n, (∑ j ∈ Ico 1 m, pair i j f * pair (n-i) (m-j) g / j) / i := by
  rw [double_cut]
  simp only [pair.mul, pair_prod]

theorem cut_branches (n m : ℕ) (f : Tree → Tree → ℝ) :
    pair n m (both fun x y _ _ => f x y) =
      ∑ i ∈ Ico 1 n, (∑ j ∈ Ico 1 m, pair i j f / j) / i := by
  rw [double_cut]
  refine sum_congr rfl fun i hi => ?_
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have := (mem_Ico.mp hi).2
  have := (mem_Ico.mp hj).2
  simp only [pair.const (show 0 < n-i by omega) (show 0 < m-j by omega)]

end Variation
