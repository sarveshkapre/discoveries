module

public import QuetExtremes
public import QuetUpper

@[expose] public section

/-!
# A094589 from the recurrence alone

The coefficient expansion and the two extreme-value laws depend on no
phase data. The finer formula with error o(n) uses the block wave of a
short prefix. The prefix lemma rewrites every wave value in that formula
in terms of two consecutive entries of the supplied sequence.
-/

namespace Quet
open Real Filter Topology Asymptotics
noncomputable section

/-- All wave arguments at each used scale (including the inner integrals)
can be read from a prefix of length at most 4√n. -/
theorem prefix_of_rule {b : ℕ → ℕ} (hb : FollowsRule b) {n : ℕ} (hn : 3 ≤ n)
    (i : ℕ) {t : ℝ} (ht : 1 ≤ t) (ht' : t ≤ zoom (start n) i) :
    ∃ p : ℕ, 1 ≤ p ∧ (p:ℝ)+1 ≤ 4*√n ∧ (b p:ℝ) ≤ clock t ∧ clock t < b (p+1) ∧
      ripple t = phase ((clock t - b p)/((b (p+1):ℝ) - b p)) + 1/6 := by
  have ht0 : t ≤ start n := ht'.trans (zoom_anti (start_ge hn) (Nat.zero_le i))
  have hct : clock t ≤ n := by
    have hh := clock_start n
    unfold clock at *
    linarith only [ht0,hh,Real.sqrt_le_sqrt ht0]
  obtain ⟨p,j,h⟩ := aligned_exists ht
  have he := cell_of_block (clock_ge ht) h.block
  have hp := h.block.root_index.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (h.fl.trans hct)) (by norm_num))
  have hu : 1 ≤ √n := Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  refine ⟨p,he.1,by linarith only [hp,hu],?_⟩
  rw [hb.unique he.1,hb.unique (show 1 ≤ p+1 by omega)]
  refine ⟨he.2.1,he.2.2,?_⟩
  rw [ripple,centered,wave_cell he,arc,step_cast he.1,add_sub_cancel_left]

def normalized (b : ℕ → ℕ) (n : ℕ) := ((n:ℝ)^2/2 - b n - seriesPart n) / n

lemma FollowsRule.rate {b : ℕ → ℕ} (hb : FollowsRule b) : normalized b = e := by
  funext n
  by_cases hn : n = 0
  · simp [normalized,e,hn]
  rw [normalized,hb.unique (show 1 ≤ n by omega),e,remainder,gap]

/-- The complete expansion, with no asymptotic, regularity or monotonicity
hypothesis on the input sequence. Index zero is immaterial. -/
theorem complete {b : ℕ → ℕ} (hb : FollowsRule b) :
    (∀ r : ℕ, Tendsto (fun n : ℕ => ((n:ℝ)^2/2-b n-approx r n)/(n:ℝ)^exponent r)
      atTop (𝓝 (coeff r)) ∧ 0 < (-1:ℝ)^r * coeff r) ∧
    (∀ n : ℕ, Summable (fun k => |term k n|)) ∧
    ((fun n : ℕ => (n:ℝ)^2/2-b n-seriesPart n) =O[atTop]
      (fun n : ℕ => (n:ℝ)*log (log n))) ∧
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (n:ℝ)*log (log n)/112 ≤ |(n:ℝ)^2/2-b n-seriesPart n|) ∧
    Tendsto (fun n : ℕ => ((n:ℝ)^2/2-b n-seriesPart n-n*oscillation (start n))/n) atTop (𝓝 0) ∧
    BothExtremes (normalized b) := by
  refine ⟨fun r => (expansion_of_rule hb r).2,absolute_convergence,
    sharp_upper.congr' ?_ (EventuallyEq.refl _ _),?_,fine_of_rule hb,hb.rate ▸ extremes⟩
  · filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hb.unique hn,remainder,gap]
  intro N
  obtain ⟨n,hn,hh⟩ := sharp_lower (N+1)
  refine ⟨n,by omega,?_⟩
  rw [hb.unique (show 1 ≤ n by omega)]
  exact hh

end
end Quet
