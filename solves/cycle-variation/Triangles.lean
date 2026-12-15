import Intersections
namespace NestedCut.Four
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

namespace SDP
open Finset

variable {α : Type} [DecidableEq α]


namespace Node
variable (a b c : Node α)

lemma t_pos : 0 < t := by unfold t; positivity
lemma t_le : t ≤ 3/2 := by unfold t; nlinarith [sqrt_sq]

def base : ℝ := a.ov b + (if a.mid = b.mid then (2:ℝ) else 0) - t * a.mixNum b
def K : ℝ := if a = b then 4 + t else a.base b

lemma diag : a.K a = 4 + t := if_pos rfl
lemma symm : a.K b = b.K a := by
  unfold K base
  simp only [ov_comm a b, mix_comm a b,eq_comm (a:=a),eq_comm (a:=a.mid)]

lemma floorK : (a.ov b : ℝ) - t * a.mixNum b ≤ a.K b := by
  unfold K base
  split_ifs with h h
  · subst b; rw [a.nohit a rfl, (a.ov_two a).mpr rfl]
    push_cast; linarith [t_pos]
  · linarith
  · simp

lemma base_le : a.base b ≤ a.K b := by
  unfold K
  split
  · subst b
    simp [base,a.nohit a rfl,(a.ov_two a).mpr rfl]
    linarith [t_pos]
  · exact le_rfl

theorem perimeter : -(4+t) ≤ a.K b + b.K c + c.K a := by
  have h1 : (a.mixNum b : ℝ) + b.mixNum c + c.mixNum a ≤
      3 + ((a.ov b : ℝ) + b.ov c + c.ov a) := by exact_mod_cast a.total b c
  have h2 : (a.mixNum b : ℝ) + b.mixNum c + c.mixNum a ≤ 4 := by
    exact_mod_cast a.around b c
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ t - 1 by
    unfold t; nlinarith [Real.sqrt_nonneg 2,sqrt_sq])
  linarith only [h1,h3,t_le,a.floorK b,b.floorK c,c.floorK a]

lemma center_path (hm : a.mid = c.mid) :
    a.base c + c.base b ≤ 4+t + a.base b := by
  have hp : (a.ov c : ℝ) + c.ov b ≤ 2 + (a.ov b : ℝ) := by exact_mod_cast a.ov_path b c
  have hq : (a.mixNum b : ℝ) ≤ (c.mixNum b : ℝ) + 1 := by exact_mod_cast a.same_mid_mix b c hm
  unfold base
  rw [a.nohit c hm, hm, if_pos rfl]
  push_cast
  linarith only [hp,mul_le_mul_of_nonneg_left hq t_pos.le]

lemma base_symm : a.base b = b.base a := by
  unfold base
  simp only [ov_comm a b,mix_comm a b,eq_comm (a:=a.mid)]

lemma base_path : a.base c + c.base b ≤ 4+t + a.base b := by
  by_cases h : a.mid = c.mid
  · exact a.center_path b c h
  by_cases j : b.mid = c.mid
  · rw [base_symm a c,base_symm c b,add_comm,base_symm a b]
    exact b.center_path a c j
  have h0 : (a.ov b : ℝ) - t * a.mixNum b ≤ a.base b := by
    unfold base; split <;> linarith
  unfold base
  rw [if_neg h,if_neg (Ne.symm j)]
  unfold base at h0
  rcases a.path_aux b c with hq | hp
  · have hq' : (a.mixNum b : ℝ) ≤ (a.mixNum c : ℝ) + c.mixNum b + 1 := by exact_mod_cast hq
    have hp : (a.ov c : ℝ) + c.ov b ≤ 2 + (a.ov b : ℝ) := by exact_mod_cast a.ov_path b c
    linarith only [h0,hp,mul_le_mul_of_nonneg_left hq' t_pos.le]
  · have hp' : (a.ov c : ℝ) + c.ov b ≤ 2 := by exact_mod_cast hp
    have hq : (a.mixNum b : ℝ) ≤ 2 := by exact_mod_cast (show a.mixNum b ≤ 2 by
      have := a.cap b; omega)
    have hz : 0 ≤ (a.ov b : ℝ) := Nat.cast_nonneg _
    have hn (x y : Node α) := mul_nonneg t_pos.le (Nat.cast_nonneg (α:=ℝ) (x.mixNum y))
    linarith only [h0,hp',hz,hn a c,hn c b,t_le,mul_le_mul_of_nonneg_left hq t_pos.le]

theorem triangle : a.K c + c.K b ≤ 4+t + a.K b := by
  by_cases h : a = c
  · subst c; rw [diag]
  by_cases j : c = b
  · subst c; rw [diag, add_comm]
  unfold K
  rw [if_neg h,if_neg j]
  exact (a.base_path b c).trans (add_le_add_right (a.base_le b) _)

end Node

end SDP

end
end NestedCut.Four
