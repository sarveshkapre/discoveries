import Boundary
/-! Convergence by Fekete's lemma on the free-boundary counts. No
irreducibility or spectral assumptions are needed to prove convergence. -/
namespace InitialPermutable.Swap
open Filter Topology Real
noncomputable section

def mass (h k : ℕ) := log (W h k : ℝ)
def sizeLog (n : ℕ) := log (count n : ℝ)
def rate (n : ℕ) := sizeLog n / n
theorem cpos (n : ℕ) : 0 < (count n : ℝ) := by exact_mod_cast count_pos n
theorem wpos (h k : ℕ) : 0 < (W h k : ℝ) := by exact_mod_cast Wpos h k
theorem mass_nonneg (h k : ℕ) : 0 ≤ mass h k :=
  log_nonneg (by exact_mod_cast Wpos h k : (1:ℝ) ≤ W h k)
theorem size_nonneg (n : ℕ) : 0 ≤ sizeLog n :=
  log_nonneg (by exact_mod_cast count_pos n : (1:ℝ) ≤ count n)

theorem log_bound (n : ℕ) : sizeLog n ≤ n * log 2 := by
  have hc : count n ≤ 2^n := by rw [count, Nat.card_eq_fintype_card]; exact count_le_two_pow n
  rw [← Real.log_pow]
  exact Real.log_le_log (cpos n) (by exact_mod_cast hc)

theorem mass_sub (h : ℕ) : Subadditive (mass h) := by
  intro k l
  unfold mass
  rw [← log_mul (wpos h k).ne' (wpos h l).ne']
  exact log_le_log (wpos _ _) (by exact_mod_cast submul h k l)

def pressure (h : ℕ) := (mass_sub h).lim

theorem mass_lim (h : ℕ) :
    Tendsto (fun k : ℕ => mass h k / k) atTop (𝓝 (pressure h)) := by
  apply (mass_sub h).tendsto_lim
  exact ⟨0, by rintro _ ⟨k,rfl⟩; exact div_nonneg (mass_nonneg h k) (by positivity)⟩

theorem upper_log (h k : ℕ) : sizeLog (2^h*k) ≤ sizeLog k + mass h k := by
  unfold sizeLog mass
  rw [← log_mul (cpos k).ne' (wpos h k).ne']
  exact log_le_log (cpos _) (by exact_mod_cast upper h k)

theorem lower_log (h k : ℕ) : mass h k ≤ sizeLog (2^h*(k+1)) := by
  exact log_le_log (wpos _ _) (by exact_mod_cast lower h (k+1) (by omega))

theorem log_mono {a b : ℕ} (ha : 1 ≤ a) (hb : a ≤ b) : sizeLog a ≤ sizeLog b :=
  log_le_log (cpos _) (by exact_mod_cast count_mono_from_one ha hb)

/-- Fixed shifts in the argument or in the normalization have no effect. -/
theorem shifted {f : ℕ → ℝ} {L : ℝ} (hf : Tendsto (fun k : ℕ => f k / k) atTop (𝓝 L))
    (a b : ℕ) : Tendsto (fun k : ℕ => f (k+a) / (↑k+(b:ℝ))) atTop (𝓝 L) := by
  have hc (j : ℕ) : Tendsto (fun k : ℕ => ((k:ℝ)+j) / k) atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x := (j:ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))
    have ht := (tendsto_const_nhds (x := (1:ℝ))).add hh
    rw [add_zero] at ht
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [add_div, div_self (by positivity : (k:ℝ) ≠ 0)]
  have ht := ((hf.comp (tendsto_add_atTop_nat a)).mul (hc a)).div (hc b) one_ne_zero
  rw [mul_one, div_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  simp only [Pi.div_apply, Function.comp_apply, Nat.cast_add]
  have h1 : (k:ℝ) + a ≠ 0 := by positivity
  have h2 : (k:ℝ) + b ≠ 0 := by positivity
  have h3 : (k:ℝ) ≠ 0 := by positivity
  field_simp

def lo (h k : ℕ) := mass h k / ((k:ℝ)+2) / 2^h
def hi (h k : ℕ) := ((mass h (k+2) + ((k:ℝ)+2)*log 2) / k) / 2^h

theorem lo_lim (h : ℕ) : Tendsto (lo h) atTop (𝓝 (pressure h / 2^h)) := by
  unfold lo
  simpa only [ add_zero, Nat.cast_ofNat] using (shifted (mass_lim h) 0 2).div_const ((2:ℝ)^h)

theorem hi_lim (h : ℕ) : Tendsto (hi h) atTop (𝓝 ((pressure h + log 2) / 2^h)) := by
  have hc : Tendsto (fun k : ℕ => ((k:ℝ)*log 2)/k) atTop (𝓝 (log 2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    have : (k:ℝ) ≠ 0 := by positivity
    field_simp
  have ht := ((shifted (mass_lim h) 2 0).add (shifted (f := fun k => (k:ℝ)*log 2) hc 2 0)).div_const ((2:ℝ)^h)
  unfold hi
  simpa only [ Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_ofNat, add_div] using ht

theorem bracket (h k n : ℕ) (hk : 0 < k)
    (hl : 2^h*(k+1) ≤ n) (hu : n ≤ 2^h*(k+2)) : lo h k ≤ rate n ∧ rate n ≤ hi h k := by
  have hp : 0 < 2^h*(k+1) := by positivity
  have hn : 0 < n := hp.trans_le hl
  have hh : 2^h*k ≤ n := (Nat.mul_le_mul_left _ (by omega : k ≤ k+1)).trans hl
  have hl' := (lower_log h k).trans (log_mono hp hl)
  have hu' := (log_mono hn hu).trans ((upper_log h (k+2)).trans
    (show sizeLog (k+2) + mass h (k+2) ≤ mass h (k+2) + ((k:ℝ)+2)*log 2 by
      rw [add_comm (sizeLog _)]; exact add_le_add le_rfl (by simpa using log_bound (k+2))))
  unfold rate lo hi
  simp only [div_div]
  constructor
  · refine div_le_div₀ (size_nonneg n) hl' (by positivity) ?_
    rw [mul_comm]
    exact_mod_cast hu
  · refine div_le_div₀ (le_trans (size_nonneg n) hu') hu' (by positivity) ?_
    rw [mul_comm]
    exact_mod_cast hh
end
end InitialPermutable.Swap
