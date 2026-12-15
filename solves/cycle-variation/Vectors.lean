import Triangles
import Mathlib.Data.Fintype.Powerset
namespace NestedCut.Four
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

namespace SDP
open Finset

variable {α : Type} [DecidableEq α]


namespace Node
variable (a b : Node α)

def endAt (i : α) : ℝ := if i ∈ a.ends then 1 else 0
def atCenter (i : α) : ℝ := if i = a.mid then 1 else 0
def coord (i : α) := a.endAt i - t * a.atCenter i
def extra (u : Finset α) : ℝ := if u = a.supp then Real.sqrt t else 0

lemma t_sq : t^2 = 2 := sqrt_sq

lemma explicit_K :
    a.K b = (a.ov b : ℝ) + (if a.mid = b.mid then 2 else 0)
      - t * ((a.hit b : ℝ) + b.hit a) + (if a.supp = b.supp then t else 0) := by
  by_cases h : a = b
  · subst b
    simp [diag,(a.ov_two a).mpr rfl,hit,a.out]
    ring
  · have he := a.mix_exact b h
    unfold K base
    rw [if_neg h, ← Nat.cast_add, he, Nat.cast_add]
    split_ifs <;> push_cast <;> ring

variable [Fintype α]

lemma ends_dot : ∑ i, a.endAt i * b.endAt i = (a.ov b : ℝ) := by
  have h (i : α) : a.endAt i * b.endAt i =
      (if i ∈ a.ends ∩ b.ends then (1:ℝ) else 0) := by
    simp only [endAt,mem_inter]
    split_ifs <;> simp_all
  simp [h,ov]
  congr 1; ext; simp

lemma cross_dot : ∑ i, a.atCenter i * b.endAt i = (a.hit b : ℝ) := by
  simp [atCenter,endAt,hit]

lemma center_dot : ∑ i, a.atCenter i * b.atCenter i =
    if a.mid = b.mid then (1:ℝ) else 0 := by simp [atCenter,eq_comm (a:=b.mid)]

lemma extra_dot : ∑ u, a.extra u * b.extra u = if a.supp = b.supp then t else 0 := by
  simp [extra,ite_mul, mul_ite, Real.mul_self_sqrt t_pos.le,eq_comm (a:=b.supp)]

theorem gram : a.K b = (∑ i, a.coord i * b.coord i) + ∑ u, a.extra u * b.extra u := by
  have h (i : α) : a.coord i * b.coord i =
      a.endAt i * b.endAt i - t * (a.atCenter i * b.endAt i) -
      t * (b.atCenter i * a.endAt i) + t^2 * (a.atCenter i * b.atCenter i) := by
    unfold coord; ring
  simp only [h,sum_add_distrib,sum_sub_distrib,← mul_sum,cross_dot,center_dot,ends_dot,
    extra_dot,t_sq,explicit_K]
  split_ifs <;> ring

end Node

end SDP

end
end NestedCut.Four
