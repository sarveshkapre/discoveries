import PAIndependent

/-!
# The expected maximum in the finite degree-attachment experiment

This file uses the actual insertion-slot experiment of the first
theorem. It needs no continuous-time tree, asymptotic coupling or
fresh-start hypothesis. The tail proof's deterministic charge applies
to the maximizing size itself, so there is no need to pick a threshold.
-/

noncomputable section
open Real
namespace PA.Degree
open PA.Tree

/-- Unrooted optimum, in the same convention as `PA.Common`. -/
def optimum (t g : Tree) : ℕ := sSup {z | Common t g z}

private theorem singleton (t g : Tree) : Common t g 1 := by
  have h (u : Tree) (ys : List Tree) : Match u ys 1 := by
    induction u with
    | tip => exact rfl
    | fork s u _ ih => exact Or.inl ih
  obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos
    (show 0 < (roots g []).length by rw [root_count]; exact sz_pos g)
  exact ⟨t, List.mem_cons_self, y, hy, h _ _⟩

theorem bound {t g : Tree} {z : ℕ} (m : Common t g z) : z ≤ sz g := by
  obtain ⟨_, _, y, hy, h⟩ := m
  have le := (sizes h).2
  rw [child_size, root_size hy, Snil] at le
  have hz : (z:ℝ) ≤ w g := by linarith
  exact_mod_cast (show (z:ℝ) ≤ sz g from hz)

theorem realizes (t g : Tree) : Common t g (optimum t g) :=
  Nat.sSup_mem (s := {z | Common t g z}) ⟨1, singleton _ _⟩ ⟨sz g, fun _ h => bound h⟩

theorem maximal {t g : Tree} {z : ℕ} (m : Common t g z) : z ≤ optimum t g :=
  le_csSup (s := {z | Common t g z}) ⟨sz g, fun _ h => bound h⟩ m

theorem optimum_le (t g : Tree) : (optimum t g : ℝ) ≤ w g :=
  Nat.cast_le.mpr (bound (realizes t g))

theorem hit_iff (g a b : Tree) (x : ℝ) :
    hit x g a b = 1 ↔ x ≤ (optimum (fork a b) g : ℝ) := by
  unfold hit
  split
  · rename_i h
    obtain ⟨z, hm, hx⟩ := h
    exact iff_of_true rfl (hx.trans (Nat.cast_le.mpr (maximal hm)))
  · rename_i h
    exact iff_of_false zero_ne_one (fun hx => h ⟨_, realizes _ _, hx⟩)

/-- A fixed comparison tree. The seeded tree has exactly the same order. -/
def hostMean (g : Tree) : ℝ := seed (sz g - 2) fun a b => optimum (fork a b) g

/-- Average the pointwise charge under the two independent planted
experiments appearing in a fixed seed split. -/
theorem mean_at_scale (p : Config) (hb : 4*L^3 ≤ p.B) (h : ℕ) {g : Tree}
    (lo : L^h ≤ w g) (hi : w g ≤ L^(h+1)) (size : 2 ≤ sz g) :
    hostMean g ≤ (2 + 4*p.A) * w g * p.θ^h := by
  apply seed_bound
  intro i j e
  have hg := wp g
  have hi' : (i:ℝ)+1 ≤ w g := by unfold w; exact_mod_cast (show i+1 ≤ sz g by omega)
  have hj' : (j:ℝ)+1 ≤ w g := by unfold w; exact_mod_cast (show j+1 ≤ sz g by omega)
  have le : E i (fun u => E j (fun v => (optimum (fork u v) g:ℝ) * w g^2)) ≤
      E i (fun u => E j (fun v => 2 * (w g^3 * p.θ^h) + p.excess h g u + p.excess h g v)) := by
    refine Emono fun u hu => Emono fun v hv => ?_
    exact p.unrooted h (by rw [w_of hu]; exact hi') (by rw [w_of hv]; exact hj')
      (realizes (fork u v) g)
  simp only [Emul', Eplus, Econst] at le
  unfold pair
  apply le_of_mul_le_mul_right _ (show 0 < w g^2 by positivity)
  linarith only [le, p.expectation hb h lo hi hi', p.expectation hb h lo hi hj']

/-- Saving in the first moment, twice the exponent used for the
polynomial probability bound in Theorem 1. -/
def saving : ℝ := -(log cfg.θ) / log L

def constant : ℝ := (2+4*cfg.A)/cfg.θ

theorem saving_pos : 0 < saving :=
  div_pos (neg_pos.mpr (log_neg cfg.tp cfg.theta.2)) (log_pos L1)

theorem constant_pos : 0 < constant :=
  div_pos (add_pos (by norm_num) (mul_pos (by norm_num) cfg.Ap)) cfg.tp

/-- An unconditional bound for the expected optimum against *any*
independently prescribed host of the same order. -/
theorem mean_gap (g : Tree) (hg : 2 ≤ sz g) :
    hostMean g ≤ constant * w g ^ (1-saving) := by
  obtain ⟨h, lo, hi⟩ := exists_nat_pow_near (w_one g) L1
  have hl := log_pos L1
  have hp := wp g
  have f : L ^ (-saving) = cfg.θ := by
    rw [rpow_def_of_pos Lp, saving, show log L * -(-log cfg.θ / log L) = log cfg.θ by field_simp]
    exact exp_log cfg.tp
  have step : cfg.θ^(h+1) ≤ w g ^ (-saving) := by
    have small := rpow_le_rpow_of_nonpos hp hi.le (neg_nonpos.mpr saving_pos.le)
    rw [← rpow_natCast_mul Lp.le, mul_comm (↑(h+1):ℝ),
      rpow_mul_natCast Lp.le, f] at small
    exact small
  refine (mean_at_scale cfg le_rfl h lo hi.le hg).trans ?_
  apply le_of_mul_le_mul_right _ cfg.tp
  rw [constant, div_mul_eq_mul_div, div_mul_cancel₀ _ cfg.tp.ne',
    sub_eq_add_neg, rpow_add hp, rpow_one]
  have hA := cfg.Ap
  rw [pow_succ] at step
  linarith only [mul_le_mul_of_nonneg_left step (by positivity : 0 ≤ (2+4*cfg.A)*w g)]

end PA.Degree
