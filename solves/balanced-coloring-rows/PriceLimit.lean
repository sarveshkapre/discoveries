import RowSelection
import FractionalPrice

/-! Sum the subset bounds. Outside contacts are measured in units
    of r. A zero contact is recorded in a vertex's own row. -/
namespace PriceLimit
open Finset FractionalPrice
variable {V I : Type*} [Fintype V] [Fintype I]

def available (r d M : ℝ) (n : V → ℝ) :=
  ∀ t : Finset V, (∀ x ∈ t, 0 < n x) →
    2 * (∑ x ∈ t, (r * (n x - d) - 1)) ≤ 2*(M-(r-1)*r*d) + t.card * ((t.card : ℝ)-1)

theorem localCost (r d M : ℝ) (n : V → ℝ) (hn : ∀ x, 0 ≤ n x)
    (hd : -(73/1000) ≤ d) (test : available r d M n)
    (mass : 7*(∑ x, n x) ≤ r) :
    (r-1)*r*d + r * (∑ x, paid d (n x)) ≤ M + 2*∑ x, n x := by
  classical
  let t := univ.filter (fun x => 0 < n x)
  have hall : ∑ x ∈ t, choice d (n x) ≤ 2*∑ x, n x := by
    calc
      _ ≤ ∑ x ∈ t, 2*n x := sum_le_sum (fun x _ => (bounds _ _ (hn x)).2.2.1)
      _ ≤ ∑ x, 2*n x := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun x _ _ => mul_nonneg (by norm_num) (hn x))
      _ = _ := (mul_sum ..).symm
  have eq : ∑ x ∈ t, paid d (n x) = ∑ x, paid d (n x) := by
    refine sum_subset (subset_univ _) ?_
    intro x _ hx
    have e : ¬ d+1/7 < n x := by
      simp [t] at hx
      linarith
    simp only [paid, choice, ite_eq_right e, zero_mul]
  rw [← eq]
  apply le_trans _ (add_le_add_right hall _)
  exact RowSelection.arrivals t (fun x => choice d (n x)) n r d M
    (fun x => ⟨(bounds _ _ (hn x)).1,(bounds _ _ (hn x)).2.1⟩)
    (fun s h => test s (fun x hx => (mem_filter.mp (h hx)).2)) (by linarith)

theorem total (r : ℝ) (d M : I → ℝ) (n : V → I → ℝ) (hn : ∀ x i, 0 ≤ n x i)
    (hd : ∀ i, -(73/1000) ≤ d i) (s : r*(∑ i, d i)=1)
    (test : ∀ i, available r (d i) (M i) (fun x => n x i))
    (mass : ∀ i, 7*(∑ x, n x i) ≤ r) :
    (r-1) + r*(∑ x, ∑ i, paid (d i) (n x i)) ≤
       (∑ i, M i) + 2*(∑ i, ∑ x, n x i) := by
  have v := sum_le_sum (s := univ) (fun i _ =>
    localCost r (d i) (M i) (fun x => n x i) (fun x => hn x i) (hd i) (test i) (mass i))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    mul_assoc (r-1) r,s,mul_one] at v
  rw [sum_comm]
  exact v

#print axioms localCost
#print axioms total
end PriceLimit
