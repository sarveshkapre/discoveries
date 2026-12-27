import Variation.Scale

/-!
# A strict polynomial saving

A gap below one, however small, suffices. The angular estimate is
deliberately coarse. We need it on every large pair of sizes but
need a small-size exception on only one side.
-/

noncomputable section
namespace Variation.Gap
open Real

def boundC (q : ℕ) := 2 + (1/narrow)^(q+1)

theorem bound_ge (q : ℕ) : 2 ≤ boundC q := by
  have := narrow_pos
  exact le_add_of_nonneg_right (by positivity)

theorem induction_step {n m q : ℕ} (hn : 0 < n) (hm : 0 < m) (hq : Damped q) :
    moment R (q+1) n m ≤ boundC q * scale q n m := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    have p := bound_ge q
    have z := narrow_pos
    rcases le_total ((1:ℝ)) (narrow*m) with w | w
    · have h := scale_contract hn hm w hq (by linarith : 0 ≤ boundC q)
        (fun i j hi hj hin _ => ih i hin hi hj)
      have g := mul_le_mul_of_nonneg_right p (scale_pos q hn hm).le
      linarith [scale_pos q hn hm]
    have le : (m:ℝ) ≤ 1/narrow := (le_div_iff₀ z).mpr (by linarith)
    have v : moment R (q+1) n m ≤ (1/narrow)^(q+1) := by
      refine le_trans ?_ (pair.const hn hm ((1/narrow)^(q+1))).le
      exact pair.mono fun t u _ hu => pow_le_pow_left₀ (R_nonneg _ _)
        ((R_right t u).trans (by rw [hu]; exact le)) _
    exact (v.trans (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2))).trans
      (le_mul_of_one_le_right (by linarith : 0 ≤ boundC q) (scale_ge q hn hm))

private theorem diag {q n : ℕ} :
    ((n:ℝ)^(2*exponent q / ((q+1:ℕ):ℝ)))^(q+1) = scale q n n := by
  rw [← rpow_mul_natCast (Nat.cast_nonneg _), div_mul_cancel₀ _ (by positivity),
    Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_two, scale, sq]

/-- The upper gap is proved here from the finite parent law. -/
theorem saving : ∃ γ C : ℝ, 0 < γ ∧ γ < 1 ∧ 0 < C ∧
    ∀ n : ℕ, 0 < n → r n n ≤ C*(n:ℝ)^γ := by
  obtain ⟨q,hq⟩ := damping
  have hc := bound_ge q
  have pc : 0 < boundC q := by linarith
  refine ⟨2 * exponent q / ((q+1:ℕ):ℝ), boundC q, ?_, ?_, pc, ?_⟩
  · unfold exponent
    positivity
  · rw [div_lt_one (by positivity),Nat.cast_succ,exponent]
    linarith
  intro n hn
  apply (pow_le_pow_iff_left₀ (r_nonneg n n) (by positivity) (Nat.succ_ne_zero q)).mp
  rw [mul_pow, diag]
  have a := (pair_power hn hn R_nonneg q).trans (induction_step hn hn hq)
  refine a.trans (mul_le_mul_of_nonneg_right ?_ (scale_pos _ hn hn).le)
  simpa only [pow_one] using pow_le_pow_right₀
    (by linarith : 1 ≤ boundC q) (show 1 ≤ q+1 by omega)

end Variation.Gap
