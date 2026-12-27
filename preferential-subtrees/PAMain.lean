module

public import PATail
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section
namespace PA
open Real Finset

open PA.Tree

/-- Uniform polynomial loss against an arbitrary tree of the same size. -/
theorem polynomial_gap :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ g : Tree, 2 ≤ sz g →
      probability g (w g ^ (1-ε)) ≤ C * w g ^ (-ε) := by
  let p := cfg
  let ε := -Real.log p.θ / (2 * Real.log L)
  have hl := Real.log_pos L1
  have ll := Lp
  have ht := p.tp
  have hp := p.Ap
  have hε : 0 < ε := div_pos (neg_pos.mpr (Real.log_neg ht p.theta.2)) (by positivity)
  have f : L ^ (-ε + -ε) = p.θ := by
    rw [Real.rpow_def_of_pos ll]
    unfold ε
    rw [show Real.log L * (-(-Real.log p.θ/(2*Real.log L)) + -(-Real.log p.θ/(2*Real.log L))) =
      Real.log p.θ by field_simp; ring]
    exact Real.exp_log ht
  refine ⟨ε,(2+4*p.A)/p.θ,hε,by positivity,?_⟩
  intro g hg
  have gp := wp g
  obtain ⟨h,lo,hi⟩ := exists_nat_pow_near (w_one g) L1
  have a : p.θ^(h+1) ≤ w g ^ (-ε + -ε) := by
    have b := Real.rpow_le_rpow_of_nonpos gp hi.le (show -ε + -ε ≤ 0 by linarith)
    rw [← Real.rpow_natCast_mul ll.le, mul_comm (↑(h+1):ℝ),
      Real.rpow_mul_natCast ll.le,f] at b
    exact b
  have e := p.tail le_rfl h lo hi.le hg (Real.rpow_pos_of_pos gp (1-ε))
  refine le_trans e ?_
  apply (div_le_iff₀ (Real.rpow_pos_of_pos gp _)).mpr
  apply le_of_mul_le_mul_right _ ht
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_mul_cancel₀ _ ht.ne',
    mul_assoc (2+4*p.A) (w g ^ (-ε)),← Real.rpow_add gp,show -ε + (1-ε) = 1+(-ε + -ε) by ring,
    Real.rpow_add gp,Real.rpow_one]
  rw [pow_succ] at a
  linarith only [mul_le_mul_of_nonneg_left a (show 0 ≤ (2+4*p.A)*w g by positivity)]


end PA
