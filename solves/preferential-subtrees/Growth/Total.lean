import Growth.Envelope
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Counting every vertex costs nothing in the exponent

A depth-h matching has at most h+1 layers. For a repeated block we pay
for this number of layers once, *after* taking the power. This removes
the factor altogether. Both means need a restart law. For total size
the restart takes place at every old vertex, using only new children.
-/

noncomputable section
open Finset Real Filter
open scoped NNReal Topology

namespace PA.Frontier.Mean

/-- An exponential cannot hide behind a linear prefactor at every power. -/
theorem le_of_pow_le_linear {x y : ℝ} (hy : 0 < y) (h : ℕ)
    (bound : ∀ b : ℕ, x ^ b ≤ ((b:ℝ)*h + 1) * y ^ b) : x ≤ y := by
  by_contra! lt
  have hr : 1 < x / y := (one_lt_div hy).mpr lt
  have lim := ((tendsto_pow_const_div_const_pow_of_one_lt 1 hr).mul_const (h:ℝ)).add
    (tendsto_pow_const_div_const_pow_of_one_lt 0 hr)
  obtain ⟨b, hb⟩ := (lim.eventually_lt_const (u := 1) (by simp)).exists
  have pos : 0 < (x/y)^b := pow_pos (zero_lt_one.trans hr) _
  have small : ((b:ℝ)*h + 1)/(x/y)^b < 1 := by
    simpa only [pow_one, pow_zero, add_div, div_mul_eq_mul_div] using hb
  have smaller := (div_lt_one pos).mp small
  rw [div_pow] at smaller
  exact (not_lt_of_ge (bound b)) ((lt_div_iff₀ (pow_pos hy b)).mp smaller)

variable {k : ℕ} [NeZero k] {α : ℝ} {F T : Mean k α}

/-- The only comparisons needed between the rooted total and the frontier.
Both follow by reading off the layers of a feasible matching. -/
structure Layers (F T : Mean k α) : Prop where
  one : ∀ h t, F.value h (diagonal k t) ≤ T.value h (diagonal k t)
  all : ∀ h t, T.value h (diagonal k t) ≤ ∑ i ∈ range (h+1), F.value i (diagonal k t)

/-- Repeat a total-size block before charging the frontier bound once per layer. -/
theorem Layers.diagonal_le (L : Layers F T) (h : ℕ) (t : ℝ≥0) :
    T.value h (diagonal k t) ≤ exp (F.gamma * t) := by
  apply le_of_pow_le_linear (exp_pos _) h
  intro b
  have time : (∑ _i ∈ range b, diagonal k t) = diagonal k (b * t) := by
    ext i
    simp [Finset.sum_apply, diagonal, nsmul_eq_mul]
  have rep := T.product_le (range b) h (fun _ => diagonal k t)
  rw [time, prod_const, card_range] at rep
  apply (rep.trans (L.all (b*h) (b*t))).trans
  have byDepth := sum_le_card_nsmul (range (b*h+1)) (fun i => F.value i (diagonal k (b*t)))
    (exp (F.gamma * (↑(b*t : ℝ≥0) : ℝ))) (fun i _ => F.diagonal_le i _)
  rw [card_range, nsmul_eq_mul] at byDepth
  push_cast at byDepth
  rwa [← exp_nat_mul, show (b:ℝ) * (F.gamma*t) = F.gamma*(b*t) by ring]

/-- A candidate exponential envelope bounds the variational rate. -/
theorem gamma_le_of_diagonal {g : ℝ} (hg : 0 ≤ g)
    (env : ∀ h t, F.value h (diagonal k t) ≤ exp (g*t)) : F.gamma ≤ g := by
  obtain ⟨x, hx, _⟩ := F.positive_rate
  refine csSup_le ⟨x, hx⟩ ?_
  rintro _ ⟨h, t, _, ht, rfl⟩
  apply (div_le_iff₀ (show (0:ℝ) < t by exact_mod_cast ht)).mpr
  rcases (F.nonneg h (diagonal k t)).eq_or_lt with h0 | hp
  · rw [← h0, log_zero]
    positivity
  exact (log_le_iff_le_exp hp).mpr (env h t)

/-- The full rooted optimum and the best frontier have the same exponent.
In particular `T.le_exp_average` now has the original frontier rate. -/
theorem Layers.same_rate (L : Layers F T) : T.gamma = F.gamma :=
  le_antisymm (gamma_le_of_diagonal F.gamma_pos.le L.diagonal_le)
    (gamma_le_of_diagonal T.gamma_pos.le fun h t => (L.one h t).trans (T.diagonal_le h t))

end PA.Frontier.Mean
