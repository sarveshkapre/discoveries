import Variation.BasePower
import Variation.Probability

/-!
# Log-free moments for every real power

The high-moment argument on a square uses the exact critical exponent.
We only need it at arbitrarily high integer orders. Comparing with one
plus such a power covers all lower positive real orders.
-/

noncomputable section
namespace Variation
open Real Filter

private def unitBox (g : Gain γ) {n : ℕ} (hn : 2*g.K ≤ n) : Box where
  N := n
  npos := by have := g.pos; omega
  b := g.b
  bpos := g.b_pos
  D := g.factor * ((4*2^γ)*(n:ℝ)^γ)
  dpos := by
    have w := zero_lt_one.trans g.factor_gt
    have p : 0 < n := by have := g.pos; omega
    positivity
  bound := fun hi hj e f => g.rectangle (N := 1) (fun _ h => sharp_mean h)
    (by have := g.pos; omega) hn hi hj e f

theorem high_moments (q : ℝ) : ∃ (p : ℕ) (C : ℝ), q ≤ p ∧ 0 < C ∧
    ∀ᶠ n : ℕ in atTop, moment U p n n ≤ C*((n:ℝ)^γ)^p := by
  obtain ⟨g⟩ := gain_exists γ_pos γ_lt_one
  obtain ⟨j,h⟩ := exists_nat_gt (max q (8/g.b))
  have z := g.b_pos
  have w := zero_lt_one.trans g.factor_gt
  have b := budget_pos g.b j
  have t : max q (8/g.b) ≤ ((j+1:ℕ):ℝ) := h.le.trans (Nat.cast_le.mpr (by omega))
  obtain ⟨u,v⟩ := max_le_iff.mp t
  have big : 8 ≤ g.b*((j+1:ℕ):ℝ) := by rw [mul_comm]; exact (div_le_iff₀ z).mp v
  refine ⟨j+1,budget g.b j * (g.factor*(4*2^γ))^(j+1),u,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2*g.K)] with n hn
  let B := unitBox g hn
  have a := upper_control B (q := j) big B.npos B.npos le_rfl le_rfl
  rw [B.diag] at a
  rw [mul_assoc, ← mul_pow, mul_assoc g.factor]
  exact a

def realMoment (f : Tree → Tree → ℝ) (p : ℝ) (n : ℕ) := pair n n (fun t u => (f t u)^p)

/-- No vanishing extra power of n is needed. -/
theorem moment_bound {f : Tree → Tree → ℝ} (hf : ∀ t u, 0 ≤ f t u)
    (hi : ∀ t u, f t u ≤ U t u) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      realMoment f p n ≤ C*(n:ℝ)^(γ*p) := by
  obtain ⟨j,C,hj,hc,w⟩ := high_moments p
  refine ⟨1+C,by positivity,?_⟩
  filter_upwards [w,eventually_gt_atTop 0] with n hn pn
  let A := (n:ℝ)^γ
  have h : 0 < A := by unfold A; positivity
  have e (t u : Tree) : (f t u / A)^p ≤ 1 + (U t u / A)^j := by
    have x := div_nonneg (hf t u) h.le
    have y := div_nonneg (U_nonneg t u) h.le
    rcases le_total (f t u / A) 1 with a | a
    · exact (rpow_le_one x a hp.le).trans (le_add_of_nonneg_right (pow_nonneg y _))
    refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
    have k := rpow_le_rpow_of_exponent_le a hj
    rw [rpow_natCast] at k
    exact k.trans (pow_le_pow_left₀ x (div_le_div_of_nonneg_right (hi t u) h.le) _)
  have m := pair.mono (n := n) (m := n) (fun t u _ _ => e t u)
  simp only [div_rpow (hf _ _) h.le,div_pow] at m
  rw [pair.div,pair.add,pair.const pn pn,pair.div] at m
  rw [realMoment,rpow_mul (by positivity),← div_le_iff₀ (by positivity)]
  exact m.trans (add_le_add le_rfl ((div_le_iff₀ (by positivity : 0 < A^j)).mpr hn))

end Variation
