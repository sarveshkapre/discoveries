import Variation.Index

/-!
# Reading a power from integer dilations

For every b below the index, iteration at a slightly higher rate
eventually beats n^b even between the selected sizes. This avoids
any assumption on the regular variation of the mean.
-/

noncomputable section
namespace Variation
open Real Filter

theorem grow_power {b d C : ℝ} (h : b < d) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^b ≤ C*n^d := by
  have w := (tendsto_rpow_atTop (sub_pos.mpr h)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [w.eventually (eventually_ge_atTop (1/C)),eventually_gt_atTop 0] with n hn p
  change 1/C ≤ (n:ℝ)^(d-b) at hn
  rw [rpow_sub (by positivity), div_le_div_iff₀ hc (by positivity)] at hn
  linarith only [hn]

theorem absorb {b d C : ℝ} (h : b < d) (hc : 0 < C) :
    ∀ᶠ n : ℕ in atTop, C*(n:ℝ)^b ≤ n^d := by
  filter_upwards [grow_power h (inv_pos.mpr hc)] with n hn
  rwa [← le_inv_mul_iff₀ hc]

theorem GainAt.between {B : ℕ} {d : ℝ} (g : GainAt B d) (hd : 0 < d)
    {n : ℕ} (hn : 2 ≤ n) :
    ((2*(B:ℝ))^d)⁻¹*(n:ℝ)^d ≤ r n n := by
  have hi := g.1
  have z : 1 < (B:ℝ) := by exact_mod_cast (show 1 < B by omega)
  have e : (2:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨j,u,v⟩ := exists_nat_pow_near ((one_le_div (by norm_num : (0:ℝ)<2)).mpr e) z
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)] at u
  rw [div_lt_iff₀ (by norm_num : (0:ℝ)<2),pow_succ] at v
  have le : B^j*2 ≤ n := by exact_mod_cast u
  have pos : 0 < B^j*2 := by have := zero_lt_one.trans z; positivity
  refine le_trans ?_ ((g.powers j).trans (r_mono pos pos le le))
  have w : 0 < (B:ℝ) := zero_lt_one.trans z
  rw [inv_mul_le_iff₀ (by positivity),← rpow_mul_natCast w.le,mul_comm d,
    rpow_natCast_mul w.le, ← mul_rpow (by positivity) (by positivity)]
  exact rpow_le_rpow (by positivity) (by linarith only [v]) hd.le

theorem mean_lower {b : ℝ} (h : b < γ) :
    ∀ᶠ n : ℕ in atTop, (n:ℝ)^b ≤ r n n := by
  obtain ⟨d,g,u⟩ := exists_between (max_lt h γ_pos)
  obtain ⟨v,p⟩ := max_lt_iff.mp g
  obtain ⟨B,t⟩ := below_rate u
  have z : 0 < B := lt_of_lt_of_le (by decide) t.1
  filter_upwards [grow_power v (by positivity : 0 < ((2*(B:ℝ))^d)⁻¹),
    eventually_ge_atTop 2] with n a q
  exact a.trans (t.between p q)

/-- A formula requiring just single-size means. The constant loss at
each trial disappears because the trial size is free to increase. -/
theorem γ_eq :
    γ = ⨆ m : ℕ, log (r (m+1) (m+1) / 4) / log (2*((m+1:ℕ):ℝ)) := by
  let f := fun m : ℕ => log (r (m+1) (m+1) / 4) / log (2*((m+1:ℕ):ℝ))
  have ub (m : ℕ) : f m ≤ γ := le_csSup rates_bdd (block_rate (Nat.succ_pos m))
  have bd : BddAbove (Set.range f) := ⟨γ,by rintro _ ⟨m,rfl⟩; exact ub m⟩
  refine le_antisymm ?_ (ciSup_le ub)
  by_contra! w
  change iSup f < γ at w
  obtain ⟨b,q,v⟩ := exists_between w
  obtain ⟨a,p,u⟩ := exists_between v
  have h := absorb p (by positivity : 0 < 4*(2:ℝ)^b)
  obtain ⟨n,e,l,z⟩ := (h.and ((mean_lower u).and (eventually_gt_atTop 0))).exists
  obtain _|m := n
  · omega
  have k : 1 < 2*((m+1:ℕ):ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  have t : b ≤ f m := by
    have rpos := zero_lt_one.trans_le (r_one z z)
    unfold f
    rw [le_div_iff₀ (log_pos k), mul_comm b,
      le_log_iff_exp_le (by positivity),← rpow_def_of_pos (by positivity),
      mul_rpow (by norm_num) (by positivity),le_div_iff₀ (by norm_num)]
    linarith only [e,l]
  exact q.not_ge (t.trans (le_ciSup bd m))

end Variation
