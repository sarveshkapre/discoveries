module

public import QuetExpansion

@[expose] public section

/-!
# Summing the entire correction series

The estimates for finite truncations were uniform in the truncation length at
the level of one block. Here we pass that inequality to the limit at each n.
-/

namespace Quet
open Finset Real Filter Asymptotics Topology

noncomputable section

def seriesPart (n : ℕ) : ℝ := ∑' k : ℕ, term k n

def remainder (n : ℕ) : ℝ := gap n - seriesPart n

@[simp] lemma seriesPart_zero : seriesPart 0 = 0 := by
  unfold seriesPart
  have h (k : ℕ) : term k 0 = 0 := by
    have h' : 0 < exponent k := by linarith [exponent_gt k]
    rw [term,Nat.cast_zero,Real.zero_rpow h'.ne',mul_zero]
  simp [h]

@[simp] lemma remainder_zero : remainder 0 = 0 := by simp [remainder,gap]

lemma coeff_geometric (k : ℕ) : |coeff k| ≤ (1 / 2 : ℝ)^k := by
  induction k with
  | zero =>
    rw [pow_zero]
    linarith [coeff_mass 0, show ∑ k ∈ range 0, |coeff k| = 0 from sum_range_zero _]
  | succ k ih =>
    rw [pow_succ]
    linarith [coeff_decay k]

theorem absolute_convergence (n : ℕ) : Summable (fun k => |term k n|) := by
  have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)).mul_right ((n : ℝ)^2)
  apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ h
  intro k
  have hp : 0 < exponent k := by linarith [exponent_gt k]
  rw [term, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ exponent k)]
  apply mul_le_mul (coeff_geometric k) _ (by positivity) (by positivity)
  rcases n with _ | n
  · rw [Nat.cast_zero, Real.zero_rpow hp.ne']
    norm_num
  exact (Real.rpow_le_rpow_of_exponent_le
    (show (1 : ℝ) ≤ ↑(n+1) by exact_mod_cast Nat.succ_pos n)
    (by linarith [exponent_le k] : exponent k ≤ (2 : ℝ))).trans_eq (Real.rpow_two _)

theorem correction_sum (n : ℕ) : HasSum (fun k => term k n) (seriesPart n) := by
  have h : Summable (fun k => term k n) :=
    Summable.of_norm_bounded (absolute_convergence n) (fun k => (Real.norm_eq_abs _).le)
  exact h.hasSum

lemma approx_limit (n : ℕ) : Tendsto (fun r => approx r n) atTop (𝓝 (seriesPart n)) :=
  (correction_sum n).tendsto_sum_nat

lemma residual_limit (n : ℕ) : Tendsto (fun r => residual r n) atTop (𝓝 (remainder n)) :=
  tendsto_const_nhds.sub (approx_limit n)

lemma transfer_limit (p : ℕ) :
    Tendsto (fun r => transfer (residual r) p) atTop (𝓝 (transfer remainder p)) := by
  have h : Tendsto (fun r => partialSum (residual r) p) atTop (𝓝 (partialSum remainder p)) :=
    tendsto_finsetSum (range p) (fun i _ => residual_limit (i+1))
  exact h.sub (((residual_limit p).const_mul (p : ℝ)).div_const 2)

/-- A single absolute constant works even after all the powers have been removed. -/
theorem Block.remainder_error {n p j : ℕ} (h : Block n p j) :
    |remainder n - transfer remainder p| ≤ 292 * (n : ℝ) := by
  have hn := (residual_limit n).comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto ((hn.sub (transfer_limit p)).abs)
    (Eventually.of_forall fun r => h.truncation_error r)

/-- Monotone linear envelopes can be summed exactly. -/
lemma transfer_linear_bound {f : ℕ → ℝ} {p : ℕ} (hp : 1 ≤ p) {B : ℝ}
    (hb : ∀ i, 1 ≤ i → i ≤ p → |f i| ≤ (i : ℝ) * B) :
    |transfer f p| ≤ ((p : ℝ)^2 + (p : ℝ)/2) * B := by
  have sumId (q : ℕ) : partialSum (fun i => (i : ℝ) * B) q =
      (q : ℝ) * (q+1) / 2 * B := by
    induction q with
    | zero => simp [partialSum]
    | succ q ih =>
      rw [partialSum_succ, ih]
      push_cast
      ring
  have hs : |partialSum f p| ≤ (p : ℝ) * (p+1) / 2 * B := by
    rw [← sumId p]
    exact (abs_sum_le_sum_abs _ (range p)).trans (sum_le_sum fun i hi =>
      hb _ (Nat.succ_pos _) (mem_range.mp hi))
  unfold transfer
  apply (abs_sub _ _).trans
  rw [abs_div, abs_mul, Nat.abs_cast, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [mul_le_mul_of_nonneg_left (hb p hp le_rfl) (Nat.cast_nonneg (α := ℝ) p)]

/-- Shifting the logarithm down supplies slack for the cost of one transfer. -/
def weight (n : ℕ) : ℝ := max 1 (log n - 10)

lemma weight_ge (n : ℕ) : 1 ≤ weight n := le_max_left _ _

lemma weight_mono {i p : ℕ} (hi : 1 ≤ i) (hip : i ≤ p) : weight i ≤ weight p := by
  have hi' : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  exact max_le_max le_rfl (sub_le_sub_right
    (Real.log_le_log hi' (by exact_mod_cast hip : (i : ℝ) ≤ p)) _)

lemma large_index : ∀ᶠ p : ℕ in atTop,
    10 ≤ p ∧ 11 ≤ log (p : ℝ) ∧ log (p : ℝ) ≤ 1/64 * √p := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hg := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)
  filter_upwards [eventually_ge_atTop 10, (Real.tendsto_log_atTop.comp ht).eventually
    (eventually_ge_atTop 11), ht.eventually (hg.bound (by norm_num : (0 : ℝ) < 1/64))]
    with p hp hl he
  refine ⟨hp, hl, ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← Real.sqrt_eq_rpow,
    abs_of_nonneg (Real.sqrt_nonneg _)] at he
  exact (le_abs_self _).trans he

lemma Block.weight_drop {n p j : ℕ} (h : Block n p j)
    (hl : 11 ≤ log (p : ℝ)) (he : log (p : ℝ) ≤ 1/64 * √p) :
    ((p : ℝ)^2 + (p : ℝ)/2) * weight p ≤ (n : ℝ) * (weight n - 1) := by
  have hp := h.one_le
  have hp' : 0 < (p : ℝ) := by linarith
  have hn : 0 < (n : ℝ) := by nlinarith [h.index_sq]
  have hlog := Real.log_le_log (by positivity) h.index_sq
  rw [Real.log_pow, Real.log_mul (by norm_num) hn.ne'] at hlog
  push_cast at hlog
  have hw : weight p = log (p : ℝ) - 10 := max_eq_right (by linarith)
  have h1 : 2 * weight p ≤ weight n - 3 := by
    rw [hw]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8),
      show log (n : ℝ) - 10 ≤ weight n from le_max_right _ _]
  have hex : (p : ℝ)^2 + (p : ℝ)/2 ≤ 2*n + 8*p*√p := by
    have hm := le_mul_of_one_le_right hp'.le (Real.one_le_sqrt.mpr hp)
    linarith [h.change_of_variable, root_sq n, (deficit_bound h.positive).2,
      Nat.cast_nonneg (α := ℝ) j]
  have hs : 8 * (p : ℝ) * √p * weight p ≤ n := by
    calc
      _ ≤ 8 * (p : ℝ) * √p * (1/64 * √p) :=
        mul_le_mul_of_nonneg_left (by rw [hw]; linarith) (by positivity)
      _ = (p : ℝ)^2 / 8 := by linear_combination (p : ℝ) / 8 * Real.sq_sqrt hp'.le
      _ ≤ _ := by linarith [h.index_sq]
  have hx := mul_le_mul_of_nonneg_right hex (show 0 ≤ weight p by linarith [weight_ge p])
  linarith only [hx, hs, hn, mul_le_mul_of_nonneg_left h1 hn.le]

lemma Block.size_upper {n p j : ℕ} (h : Block n p j) : n ≤ 2 * p ^ 2 := by
  have g := pow_le_pow_left₀ (root_nonneg n) h.root_le 2
  rw [root_sq] at g
  exact_mod_cast (show (n : ℝ) ≤ 2 * (p : ℝ)^2 by linarith)

/-- A global envelope for the error of the infinite series. -/
theorem weighted_bound : ∃ C : ℝ, 292 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    |remainder n| ≤ (n : ℝ) * (C * weight n) := by
  obtain ⟨K,hK⟩ := eventually_atTop.1 large_index
  let N := 2 * K^2 + 1
  let C := 292 + ∑ i ∈ range N, |remainder i|
  have hc : 292 ≤ C := le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)
  have hc0 : 0 ≤ C := by linarith
  refine ⟨C,hc,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    by_cases hn0 : n < N
    · have hg : |remainder n| ≤ ∑ i ∈ range N, |remainder i| :=
        single_le_sum (f := fun i => |remainder i|) (fun _ _ => abs_nonneg _) (mem_range.mpr hn0)
      calc
        _ ≤ C := by unfold C; linarith
        _ ≤ C * weight n := le_mul_of_one_le_right hc0 (weight_ge n)
        _ ≤ _ := le_mul_of_one_le_left (mul_nonneg hc0 (by linarith [weight_ge n])) hn'
    obtain ⟨p,j,h⟩ := block_cover hn
    have hkp : K ≤ p := by
      by_contra! hpk
      have hh := Nat.pow_le_pow_left hpk.le 2
      have hg := h.size_upper
      unfold N at hn0
      omega
    obtain ⟨h10,hl,he⟩ := hK p hkp
    have hpn : p < n := by
      have h10' : (10 : ℝ) ≤ p := by exact_mod_cast h10
      exact_mod_cast (show (p : ℝ) < n by nlinarith [h.index_sq])
    have hb : ∀ i, 1 ≤ i → i ≤ p → |remainder i| ≤ (i : ℝ) * (C * weight p) := by
      intro i hi hip
      exact (ih i (hip.trans_lt hpn) hi).trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (weight_mono hi hip) hc0) (by positivity))
    have htc := transfer_linear_bound h.positive hb
    have htw := mul_le_mul_of_nonneg_left (h.weight_drop hl he) hc0
    calc
      _ ≤ |remainder n - transfer remainder p| + |transfer remainder p| :=
        by simpa only [sub_add_cancel] using
          abs_add_le (remainder n - transfer remainder p) (transfer remainder p)
      _ ≤ _ := by linarith only [h.remainder_error, htc, htw,
        mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) n)]

/-- In particular the error of the convergent sum is O(n log n). -/
theorem series_error :
    remainder =O[atTop] (fun n : ℕ => (n : ℝ) * log n) := by
  obtain ⟨C,hC,h⟩ := weighted_bound
  apply IsBigO.of_bound C
  filter_upwards [large_index] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hw : weight n ≤ log (n : ℝ) := max_le (by linarith [hn.2.1]) (by linarith)
  calc
    _ ≤ (n : ℝ) * (C * weight n) := h n (by omega)
    _ ≤ (n : ℝ) * (C * log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (by linarith)) (by positivity)
    _ = C * ((n : ℝ) * log n) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_abs_self _) (by linarith)

end
end Quet
