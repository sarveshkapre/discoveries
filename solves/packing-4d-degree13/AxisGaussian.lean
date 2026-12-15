import DensityRounding
import AxisTable
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp

namespace LatticeBound
open Real

lemma exp_pi : exp π < 93/4 := by
  have h : exp π ^ 7 < (93/4:ℝ)^7 := by
    calc
      _ = exp ((7:ℝ)*π) := by simpa using (exp_nat_mul π 7).symm
      _ < exp (22:ℝ) := exp_lt_exp.mpr (by linarith [pi_lt_d4])
      _ = exp 1 ^ 22 := by simp
      _ < (2.7182818286:ℝ)^22 := by gcongr; exact exp_one_lt_d9
      _ < _ := by norm_num
  exact lt_of_pow_lt_pow_left₀ 7 (by norm_num) h

noncomputable def weight (i : Node) : ℝ :=
  mass i * exp (-((shell i:ℝ)*π))

theorem weight_floor (i : Node) : 1 / (den i:ℝ) ≤ weight i := by
  have hn : (0:ℝ) < den i := by exact_mod_cast (scaled i).1
  have hl : (93:ℝ)^shell i ≤ (4:ℝ)^shell i * ((mass i:ℝ) * den i) := by
    exact_mod_cast (scaled i).2
  have ht : exp π ^ shell i ≤ (mass i:ℝ)*den i := by
    calc
      _ ≤ (93/4:ℝ)^shell i := by gcongr; exact exp_pi.le
      _ ≤ _ := by rw [div_pow, div_le_iff₀ (by positivity), mul_comm]; exact hl
  unfold weight
  rw [exp_neg, exp_nat_mul, ← div_eq_mul_inv, div_le_div_iff₀ hn (by positivity), one_mul]
  exact ht

#print axioms weight_floor
end LatticeBound
