import Separate
import Sharp
namespace NestedCut.Four
open MeasureTheory
noncomputable section
set_option maxHeartbeats 1500000

namespace SDP
open Finset

variable {α : Type} [DecidableEq α]


namespace Node
variable (a b c : Node α)

lemma t_lo : 1 ≤ t := by nlinarith [t_pos, t_sq]
lemma t_hi : t ≤ 17/12 := by nlinarith [t_sq]
lemma margin : -(4+t)+3/4 ≤ a.K b + b.K c + c.K a := by
  have h1 : (a.mixNum b : ℝ) + b.mixNum c + c.mixNum a ≤
      3 + ((a.ov b : ℝ) + b.ov c + c.ov a) := by exact_mod_cast a.total b c
  have h2 : (a.mixNum b : ℝ) + b.mixNum c + c.mixNum a ≤ 4 := by
    exact_mod_cast a.around b c
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ t - 1 by
    unfold t; nlinarith [Real.sqrt_nonneg 2,sqrt_sq])
  linarith only [h1,h3,t_hi,a.floorK b,b.floorK c,c.floorK a]

lemma diff_c (hm : a.mid ≠ b.mid) : a.K b ≤ 2 := by
  rw [K,if_neg (show a ≠ b from fun he => hm (congrArg mid he)),base,if_neg hm]
  have ho : (a.ov b : ℝ) ≤ 2 := by exact_mod_cast a.ov_le b
  linarith [mul_nonneg t_pos.le (Nat.cast_nonneg (α:=ℝ) (a.mixNum b))]

lemma weak (hs : a.supp ≠ b.supp) : a.K b ≤ 3 := by
  by_cases hm : a.mid = b.mid
  · have he : a ≠ b := fun e => hs (congrArg supp e)
    have hn : a.ov b ≠ 2 := fun h => he (Node.ext hm ((a.ov_two b).mp h))
    have hu : (a.ov b : ℝ) ≤ 1 := by exact_mod_cast
      (show a.ov b ≤ 1 by have := a.ov_le b; omega)
    rw [K,if_neg he,base,if_pos hm,a.nohit b hm]
    push_cast; linarith
  · linarith [a.diff_c b hm]

lemma center_hit (hm : a.mid = c.mid) (h : a.mid ≠ b.mid) (hs : a.supp = b.supp) :
    c.K b ≤ 1-t := by
  have ht : c.hit b = 1 := by
    have hh : c.hit b = a.hit b := by simp [hit, hm]
    rw [hh]; exact (a.same_diff b hs h).1
  have hd : c.mid ≠ b.mid := by rwa [← hm]
  have h1 : (1:ℝ) ≤ c.mixNum b := by exact_mod_cast ht ▸ c.hit_mix b
  have h2 : (c.ov b : ℝ) + c.mixNum b ≤ 2 := by exact_mod_cast c.cap b
  rw [K,if_neg (show c ≠ b from fun he => hd (congrArg mid he)),base,if_neg hd]
  linarith [mul_le_mul_of_nonneg_left h1 t_pos.le]

lemma slack (hs : a.supp = b.supp) (hx : a.supp ≠ c.supp) :
    a.K c + c.K b ≤ 4+t + a.K b - 1/4 := by
  have hy : c.supp ≠ b.supp := by rw [←hs]; exact Ne.symm hx
  have hu := a.weak c hx
  have hv := c.weak b hy
  by_cases hm : a.mid = b.mid
  · have he := a.same b hs hm
    rw [he,diag]; rw [he] at hu; linarith [t_lo]
  have hf : a.K b = 1-t := by
    obtain ⟨h1,h2,h3⟩ := a.same_diff b hs hm
    rw [explicit_K,if_pos hs,if_neg hm,h1,h2,h3]
    push_cast; ring
  rw [hf]
  by_cases ha : a.mid = c.mid
  · linarith [a.center_hit b c ha hm hs,t_lo]
  by_cases hb : b.mid = c.mid
  · have hd := b.center_hit a c hb (Ne.symm hm) hs.symm
    rw [symm c a] at hd
    linarith [t_lo]
  linarith [a.diff_c c ha, c.diff_c b (Ne.symm hb)]
end Node

end SDP

end
end NestedCut.Four
