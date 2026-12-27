import Variation.Graft
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Amplifying an unbalanced rectangle

Take any exponent a below one. Multiply the smaller size by K+1, and
add floor(s/K) to the larger size s. Dividing the mean by s^a leaves
a fixed multiplicative gain, provided K was chosen large enough.
-/

noncomputable section
namespace Variation
open Variation.Tree Real

/-- The two rates are chosen once and used for all later budgets. -/
structure Gain (a : ℝ) where
  K : ℕ
  pos : 0 < K
  big : a < ((K:ℝ)/(K+1))^2
  low : 0 < a
  high : a < 1

theorem gain_exists {a : ℝ} (ha : 0 < a) (h : a < 1) : Nonempty (Gain a) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2/(1-a))
  have w : 0 < 1-a := by linarith
  have g : 0 < (k:ℝ) := lt_trans (by positivity) hk
  refine ⟨⟨k,by exact_mod_cast g,?_,ha,h⟩⟩
  rw [div_lt_iff₀ w] at hk
  rw [div_pow,lt_div_iff₀ (by positivity)]
  nlinarith [mul_lt_mul_of_pos_right hk (show 0 < (k:ℝ)+1 by positivity)]

namespace Gain
variable {a : ℝ} (g : Gain a)

def c := ((g.K:ℝ)/(g.K+1))^2
def lowStep := 1/(2*(g.K:ℝ))
def factor := (1+g.c*g.lowStep)/(1+a*g.lowStep)
def jump := g.K + 1

theorem lowStep_pos : 0 < g.lowStep := by
  have := g.pos
  unfold lowStep
  positivity

theorem factor_gt : 1 < g.factor := by
  have := g.low
  have hp := g.lowStep_pos
  rw [factor,one_lt_div (by positivity)]
  exact add_lt_add_right (mul_lt_mul_of_pos_right g.big hp) _

theorem rel {d : ℝ} (h : g.lowStep ≤ d) :
    g.factor * (1+d)^a ≤ 1+g.c*d := by
  have p := g.lowStep_pos.trans_le h
  have z := g.low
  refine (mul_le_mul_of_nonneg_left
    (rpow_one_add_le_one_add_mul_self (by linarith : -1 ≤ d) z.le g.high.le)
    (le_trans zero_le_one g.factor_gt.le)).trans ?_
  have v : 0 < 1+a*g.lowStep := by have := g.lowStep_pos; positivity
  rw [factor,div_mul_eq_mul_div, div_le_iff₀ v]
  have u : a ≤ g.c := g.big.le
  nlinarith [mul_nonneg (sub_nonneg.mpr u) (sub_nonneg.mpr h)]

theorem delta {s : ℕ} (hs : 2*g.K ≤ s) :
    g.lowStep ≤ ((s/g.K:ℕ):ℝ) / s ∧ ((s/g.K:ℕ):ℝ) / s ≤ 1/g.K := by
  have z := g.pos
  have u : 0 < s := by omega
  have w := Nat.lt_mul_div_succ s z
  rw [Nat.mul_add,mul_one] at w
  have x := Nat.div_mul_le_self s g.K
  rw [lowStep,div_le_div_iff₀ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  constructor
  · rw [mul_comm _ (2 * _), mul_assoc]
    exact_mod_cast (show s ≤ 2*(g.K * (s/g.K)) by omega)
  · exact_mod_cast x

theorem hit_small {i : ℕ} (hi : 0 < i) :
    hit i (g.K*i) = (g.K:ℝ)/(g.K+1) := by
  rw [hit,Nat.cast_mul]
  field_simp
  ring

theorem hit_large {s : ℕ} (hs : 2*g.K ≤ s) :
    (g.K:ℝ)/(g.K+1) * (((s/g.K:ℕ):ℝ)/s) ≤ hit s (s/g.K) := by
  have z := g.pos
  have u : 0 < s := by omega
  have x : ((s/g.K:ℕ):ℝ) * g.K ≤ s := by exact_mod_cast Nat.div_mul_le_self s g.K
  rw [hit]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α := ℝ) (s/g.K))]

theorem increase {s i : ℕ} (hs : 2*g.K ≤ s) (hi : 0 < i) :
    g.factor * (((s+s/g.K:ℕ):ℝ)/s)^a * r i s ≤ r (g.jump*i) (s+s/g.K) := by
  have z := g.pos
  have u : 0 < s := by omega
  have ps : (s:ℝ) ≠ 0 := by positivity
  rw [jump, add_mul, one_mul, Nat.add_comm _ i]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (r_nonneg _ _)) (growth hi u _ _)
  rw [Nat.cast_add,add_div,div_self ps, g.hit_small hi]
  refine (g.rel (g.delta hs).1).trans (add_le_add le_rfl ?_)
  rw [c, sq, mul_assoc]
  exact mul_le_mul_of_nonneg_left (g.hit_large hs) (by positivity)

end Gain
end Variation
