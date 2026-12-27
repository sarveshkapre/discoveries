import Variation.Box

/-!
# From a first moment on rectangles to arbitrarily high moments

Take p=q+1 large. Repetition of a single branch costs (bp)⁻² of
the current bound. Every other term loses at least one factor of
the adjustable constant, by using the first moment of the branch.
-/

noncomputable section
namespace Variation

def cap (b : ℝ) (q : ℕ) := 4 + 8 * mix q * (1/b)^2

theorem cap_ge (b : ℝ) (q : ℕ) : 4 ≤ cap b q := by
  have := mix_nonneg q
  unfold cap
  exact le_add_of_nonneg_right (by positivity)

theorem cap_pos (b : ℝ) (q : ℕ) : 0 < cap b q := lt_of_lt_of_le (by norm_num) (cap_ge b q)

private theorem close_high {b x : ℝ} {q : ℕ} (hp : 8 ≤ b*((q+1:ℕ):ℝ)) (hx : 1 ≤ x) :
    1 + (2 * ((cap b q * x)^(q+1)*(1 / (b*((q+1:ℕ):ℝ)))^2) +
      mix q * ((x * (2*(cap b q*x)^q)) * (1/b)^2)) ≤ (cap b q*x)^(q+1) := by
  have a := cap_ge b q
  have t : 1 ≤ cap b q * x := one_le_mul_of_one_le_of_one_le (by linarith) hx
  have v := one_le_pow₀ t (n := q)
  have w : (1/(b*((q+1:ℕ):ℝ)))^2 ≤ (1/8:ℝ)^2 :=
    pow_le_pow_left₀ (div_nonneg zero_le_one (by linarith))
      (one_div_le_one_div_of_le (by norm_num) hp) _
  have pos := mul_nonneg (show 0 ≤ x by linarith) (show 0 ≤ (cap b q*x)^q by linarith)
  have h : 4 ≤ (cap b q*x)^(q+1) := by
    rw [pow_succ']
    exact le_trans (by nlinarith : 4 ≤ cap b q*x) (le_mul_of_one_le_right (by linarith) v)
  have d : 8*mix q*(1/b)^2 ≤ cap b q := by unfold cap; linarith
  have e := mul_le_mul_of_nonneg_right d pos
  have f := mul_le_mul_of_nonneg_left w (show 0 ≤ (cap b q*x)^(q+1) by linarith)
  rw [pow_succ] at f h ⊢
  linarith only [h,e,f]

namespace Box
variable (B : Box) {q : ℕ}

theorem high (hp : 8 ≤ B.b*((q+1:ℕ):ℝ)) {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (u : n ≤ B.N) (v : m ≤ B.N) :
    moment R (q+1) n m ≤ (cap B.b q * B.W n m)^(q+1) := by
  induction n using Nat.strong_induction_on generalizing m with
  | h n ih =>
    let C := cap B.b q
    have pc : 0 < C := cap_pos _ _
    have pw := B.pos hn hm
    refine (recurse hn hm q).trans (le_trans ?_ (close_high hp (B.one hn hm u v)))
    apply add_le_add le_rfl
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine product_sum hn hm (by positivity) (by linarith) ?_
      intro i j hi hj hin hjm
      refine (ih i hin hi hj (hin.le.trans u) (hjm.le.trans v)).trans ?_
      rw [B.part hn hm i j,← mul_assoc,mul_pow, mul_pow (share _ _ _)]
      simp only [share, Real.rpow_mul_natCast (by positivity : 0 ≤ (i:ℝ)/n),
        Real.rpow_mul_natCast (by positivity : 0 ≤ (j:ℝ)/m)]
      exact le_rfl
    · apply mul_le_mul_of_nonneg_left _ (mix_nonneg _)
      refine product_sum hn hm (by positivity) B.bpos ?_
      intro i j hi hj hin hjm
      have ti : 0 < n-i := by omega
      have tj : 0 < m-j := by omega
      have z := ih (n-i) (by omega) ti tj (by omega) (by omega)
      have h := one_less ti tj (mul_pos (cap_pos _ _) (B.pos ti tj)) z
      have w : moment R q (n-i) (m-j) ≤ 2*(C*B.W n m)^q :=
        h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg pc.le (B.nonneg _ _))
          (mul_le_mul_of_nonneg_left (B.mono (by omega) (by omega)) pc.le) q) (by norm_num))
      have a := B.first hi hj (hin.le.trans u) (hjm.le.trans v)
      have mpos : 0 ≤ moment R q (n-i) (m-j) :=
        pair.nonneg fun t u _ _ => pow_nonneg (R_nonneg t u) q
      refine (mul_le_mul a w mpos (B.nonneg i j)).trans ?_
      rw [B.part hn hm i j]
      dsimp only [C]
      exact le_of_eq (mul_right_comm _ _ _)

end Box
end Variation
