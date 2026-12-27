import Variation.ChildBudget

/-!
# What happens when no marked cut is central?

A short branch can be ignored. If it is the remainder that is
short, the other tree must avoid the large branch in all of its
children. The factor in `priceMark` counts vertices, not cuts.
-/

noncomputable section
namespace Variation
open Variation.Tree

def smallCut (s : ℕ) (z : ℝ) :=
  priceMark (fun i _ => i ≤ s) (fun _ a u => lost z a u)

def largeCut (s : ℕ) (z : ℝ) :=
  priceMark (fun _ j => j ≤ s) (fun x _ u => avoids z u x)

def ends (s : ℕ) (z : ℝ) (t u : Tree) :=
  2 * (smallCut s z t u + largeCut s z t u)

theorem ends_nonneg (s : ℕ) (z : ℝ) (t u : Tree) : 0 ≤ ends s z t u :=
  mul_nonneg (by norm_num) (add_nonneg
    (priceMark_nonneg (fun _ _ _ => (lost_bounds _ _ _).1) _ _)
    (priceMark_nonneg (fun _ _ _ => (avoids_bounds _ _ _).1) _ _))

theorem ends_cover {s : ℕ} {t : Tree} (ht : 2 ≤ t.order)
    (h : ∀ x a, Cut t x a → s ≤ x.order → a.order < s) (z : ℝ) (u : Tree) :
    t.order * lost z t u ≤ ends s z t u := by
  refine priceMark_full _ _ _ _ ht (lost_bounds _ _ _).1 ?_
  intro x a p
  by_cases q : x.order ≤ s
  · rw [if_pos q]
    refine (lost_small p z u).trans (le_add_of_nonneg_right ?_)
    split
    · exact (avoids_bounds _ _ _).1
    exact le_rfl
  rw [if_neg q,zero_add,if_pos (h x a p (le_of_not_ge q)).le]
  exact lost_large p z u

theorem ends_bound {n p s : ℕ} {z C : ℝ} (e : lowBudget p n z C)
    (hc : 1 ≤ C) (hs : 2*s ≤ n) (pn : 0 < n) :
    pair n n (ends s z) ≤
      2 * (s*((2:ℝ)^p*C/n^p) + s*(childFee p*C/n^p)) := by
  have pos := zero_lt_one.trans_le hc
  unfold ends
  rw [pair.mul,pair.add]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)
  · apply priceMark_le n n (orders_left _ _) (by positivity)
    intro i hi ri b
    rw [average_rest i (n-i) n hi,le_div_iff₀ (by positivity),mul_comm]
    exact e.bound (m := n) (k := 2) (by omega) (by omega) (by omega) (by omega) (by omega)
  have f := zero_lt_one.trans_le (childFee_ge p)
  apply priceMark_le n n (orders_right _ _) (by positivity)
  intro i hi ri b
  rw [average_branch i (n-i) n (by omega),pair.swap,le_div_iff₀ (by positivity),mul_comm]
  exact dry_bound e hc (by omega) le_rfl (by omega)

end Variation
