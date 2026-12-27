import Variation.Norm

/-!
# A success probability larger than any prescribed inverse power

The first moment can be taken at a power arbitrarily close to γ.
The second moment costs exactly twice γ. Truncation gives a supply
of initial successes that can be amplified by splitting the trees.
-/

noncomputable section
namespace Variation
open Filter Real

theorem excess_floor {n : ℕ} (hn : 0 < n) (z : ℝ) : r n n - z ≤ excess n n z := by
  have w := pair.mono (n := n) (m := n) (g := surplus z)
    (f := fun t u => R t u - z) (fun t u _ _ => le_max_right _ _)
  rw [pair.sub,pair.const hn hn] at w
  exact w

theorem start_chance {b d : ℝ} (hb : b < γ) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^(-d) ≤ chance n (fun t u => (n:ℝ)^b < R t u) := by
  obtain ⟨e,h,f⟩ := exists_between (max_lt hb (by linarith : γ-d/4 < γ))
  obtain ⟨v,p⟩ := max_lt_iff.mp h
  obtain ⟨C,hc,z⟩ := moment_bound U_nonneg (fun _ _ => le_rfl) (by norm_num : (0:ℝ)<2)
  filter_upwards [eventually_gt_atTop 0,mean_lower f,z,
    absorb (C := 2) v (by norm_num),
    absorb (C := 4*C) (by linarith : γ*2 < e*2 + d/2) (by positivity),
    absorb (C := 4) (by linarith : -d < -(d/2)) (by norm_num)] with n hn large high l u w
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have ht := one_le_rpow one (show 0 ≤ d/2 by linarith)
  have pn : 0 < (n:ℝ) := by positivity
  have a : 1/2 ≤ excess n n ((n:ℝ)^b)/(n:ℝ)^e := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [l,large,excess_floor hn ((n:ℝ)^b)]
  have g : moment U 2 n n / ((n:ℝ)^e)^2 / (n:ℝ)^(d/2) ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    simp only [realMoment,rpow_two] at high
    rw [rpow_add pn, rpow_mul pn.le e 2,rpow_two] at u
    unfold moment
    linarith only [high,u]
  have j := truncate_mean (n := n) (r₀ := (n:ℝ)^e) (z := (n:ℝ)^b)
    (by decide : 2 ≤ 2) (by positivity) (by positivity) ht
  rw [rpow_neg pn.le (d/2), ← one_div,le_div_iff₀ (by positivity)] at w
  have m : 4*(n:ℝ)^(-d)*(n:ℝ)^(d/2) ≤ 1 := w
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ)^(d/2))
  linarith only [m,a,g,j]

end Variation
