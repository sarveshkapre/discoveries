import Perturb
namespace NestedCut.Four
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

namespace SDP
open Finset

variable {α : Type} [DecidableEq α]


variable (k : α → α → α) (r i j : α)
variable [Fintype α]

def spike (z : Word α) := delta k (fun a => privatePart a z) i j

lemma spike_sq (h : i ≠ j) : (∑ z, spike k i j z ^ 2) = 1/8 := by
  have he (z : Word α) : spike k i j z ^ 2 =
      (if z = (i,j,k i j) then 1/16 else 0) + (if z = (j,i,k i j) then 1/16 else 0) := by
    simp only [spike,delta,privatePart]
    by_cases ha : z = (i,j,k i j)
    · subst z; simp [h]; norm_num
    rw [if_neg ha]
    split <;> norm_num
  simp [he,sum_add_distrib]; norm_num

lemma spike_le : (∑ z, spike k i j z ^ 2) ≤ 1/8 := by
  by_cases h : i = j
  · subst j; simp [spike,delta]
  · exact (spike_sq k i j h).le

omit [Fintype α] in
lemma disjoint_spike (x y : α) (z : Word α)
    (h : ¬ (i=x ∧ j=y) ∧ ¬ (i=y ∧ j=x)) :
    spike k i j z * spike k x y z = 0 := by
  simp only [spike,delta,privatePart]
  split_ifs <;> first | ring1 | grind

def charge : ℝ := ∑ z, net (delta k (fun a => privatePart a z)) r i j

lemma charge_exact (hij : i ≠ j) (hir : i ≠ r) (hjr : j ≠ r) :
    charge k r i j = -1/4 := by
  have he (z : Word α) : net (delta k (fun a => privatePart a z)) r i j =
      -(spike k i r z ^ 2) - (spike k j r z ^ 2) := by
    change spike k i j z ^ 2 - (spike k i j z - spike k i r z + spike k j r z)^2 = _
    have h1 := disjoint_spike k i j i r z (by grind)
    have h2 := disjoint_spike k i j j r z (by grind)
    have h3 := disjoint_spike k i r j r z (by grind)
    linear_combination 2*h1 - 2*h2 + 2*h3
  unfold charge
  simp only [he,sum_sub_distrib,sum_neg_distrib,spike_sq k i r hir,spike_sq k j r hjr]
  norm_num

lemma charge_le : charge k r i j ≤ 1/8 := by
  apply le_trans _ (spike_le k i j)
  apply sum_le_sum
  intro z _
  exact sub_le_self _ (sq_nonneg _)

lemma charge_uniform : charge k r i j ≤ -1/4 +
    (if i = j then (3:ℝ)/8 else 0) + (if i = r then (3:ℝ)/8 else 0) +
    (if j = r then (3:ℝ)/8 else 0) := by
  have h := charge_le k r i j
  split_ifs <;> first | linarith | rw [charge_exact k r i j (by assumption)
    (by assumption) (by assumption)]; norm_num

theorem total_charge :
    (∑ z, signSum k r (fun a => privatePart a z)) ≤
      - (Fintype.card α : ℝ)^2 / 4 + 9 * (Fintype.card α : ℝ) / 8 := by
  unfold signSum
  rw [sum_comm]
  have he : (∑ i, ∑ z, ∑ j, net (delta k (fun a => privatePart a z)) r i j) =
      ∑ i, ∑ j, charge k r i j := by
    apply sum_congr rfl
    intro i _
    exact sum_comm
  rw [he]
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => charge_uniform k r i j) ?_
  simp only [sum_add_distrib, sum_const, sum_ite_eq, sum_ite_eq', mem_univ, if_true,
    card_univ, nsmul_eq_mul, ← mul_sum]
  apply le_of_eq
  ring

end SDP

end
end NestedCut.Four
