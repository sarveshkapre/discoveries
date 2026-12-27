module

public import PAGraph
public import PAQuarter

@[expose] public section

noncomputable section
namespace PA
open Real Finset

open PA.Tree
/-- A quadratic mean majorant costs at most a factor two when every possible
starting vertex is included. -/
theorem every_start {f : Tree → ℝ} {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ i ≤ n, E i f ≤ c * ((i:ℝ)+1)^2) :
    E n (total f) ≤ 2 * c * ((n:ℝ)+1)^2 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have l : E n (K (total f)) ≤ 2*c * E n (K (fun t => w t ^ 2)) := by
      apply le_of_mul_le_mul_left _ (bp n)
      rw [child_law,mul_left_comm (b n),child_law,mul_sum]
      apply sum_le_sum
      intro i hi
      have e := mem_range.mp hi
      rw [mul_left_comm (2*c),Evalue (n := i) (f := fun t => w t ^ 2)
        (c := ((i:ℝ)+1)^2) (fun t ht => by rw [w_of ht])]
      exact mul_le_mul_of_nonneg_left (ih i e (fun j hj => hf j (hj.trans e.le))) (dp i).le
    rw [sq_kids] at l
    have eq : total f = fun t => f t + K (total f) t := funext (total_eq f)
    rw [eq,Eplus]
    linarith [hf n le_rfl, mul_nonneg hc (sq_nonneg ((n:ℝ)+1))]
end PA
