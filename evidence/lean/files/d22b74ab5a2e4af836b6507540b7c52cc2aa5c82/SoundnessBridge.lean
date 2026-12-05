import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Basic

namespace SoundnessBridge

/-- The normalized all-output and available-output swaps differ by at most
three times the excluded fraction in squared operator norm. -/
theorem reflectionScalar (c ρ : ℝ) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (hsq : c ^ 2 = 1 - ρ) : 4 - (1+c)^2 ≤ 3 * ρ := by
  have h := mul_nonneg hc₀ (sub_nonneg.mpr hc₁)
  nlinarith

variable {E : Type*} [PseudoMetricSpace E]

/-- Comparing two decompression-lookup-recompression operations. -/
theorem sandwich (origin : E) (A B M : E → E) (ε : ℝ) (hε : 0 ≤ ε)
    (hA : ∀ x y, dist (A x) (A y) ≤ dist x y)
    (hM : ∀ x y, dist (M x) (M y) ≤ dist x y)
    (radius : ∀ x, dist (M (B x)) origin ≤ dist x origin)
    (approx : ∀ x, dist (A x) (B x) ≤ ε * dist x origin) (x : E) :
    dist (A (M (A x))) (B (M (B x))) ≤ 2 * ε * dist x origin := by
  calc
    _ ≤ dist (A (M (A x))) (A (M (B x))) + dist (A (M (B x))) (B (M (B x))) :=
      dist_triangle _ _ _
    _ ≤ ε * dist x origin + ε * dist x origin :=
      add_le_add ((hA _ _).trans ((hM _ _).trans (approx _)))
        ((approx _).trans (mul_le_mul_of_nonneg_left (radius _) hε))
    _ = _ := by ring

/-- Only the reference input needs to satisfy the local comparison bound. -/
theorem step (actual : E → E) (p r r' : E) (ε : ℝ)
    (contract : ∀ x y, dist (actual x) (actual y) ≤ dist x y)
    (localBound : dist (actual r) r' ≤ ε) :
    dist (actual p) r' ≤ dist p r + ε :=
  (dist_triangle _ (actual r) _).trans (add_le_add (contract _ _) localBound)

open scoped BigOperators

theorem accumulate (p r : ℕ → E) (δ : ℕ → ℝ) (initial : p 0 = r 0)
    (oneStep : ∀ t, dist (p (t+1)) (r (t+1)) ≤ dist (p t) (r t) + δ t)
    (q : ℕ) : dist (p q) (r q) ≤ ∑ t ∈ Finset.range q, δ t := by
  induction q with
  | zero => simp [initial]
  | succ q ih =>
      rw [Finset.sum_range_succ]
      linarith [oneStep q]

/-- Subnormalized branch probabilities change by at most twice the
distance between the acceptance norms. -/
theorem squareProbability (a b : ℝ) (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b)
    (ha₁ : a ≤ 1) (hb₁ : b ≤ 1) : |a^2-b^2| ≤ 2 * |a-b| := by
  have factor : a^2-b^2 = (a-b)*(a+b) := by ring
  rw [factor, abs_mul, abs_of_nonneg (add_nonneg ha₀ hb₀)]
  calc
    _ ≤ |a-b| * (1+1) := mul_le_mul_of_nonneg_left (add_le_add ha₁ hb₁) (abs_nonneg _)
    _ = _ := by ring

end SoundnessBridge
