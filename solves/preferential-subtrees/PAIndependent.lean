import PAMain

/-! Two independent degree-attachment trees. Both are grown from an edge
to the specified order. The inner experiment uses the first draw as its
comparison tree. No restriction is imposed on the eventual embedding. -/

noncomputable section
namespace PA
open PA.Tree

/-- Probability of a common subtree of size at least x in two independent
trees of order n. The convention below order two is unused. -/
def independentProbability (n : ℕ) (x : ℝ) : ℝ :=
  seed (n - 2) (fun a b => seed (n - 2) (hit x (fork a b)))

/-- A constant upper bound on each host of order n survives averaging over
a second edge-seeded tree of that order. -/
theorem average_host {n : ℕ} (hn : 2 ≤ n) {x c : ℝ}
    (h : ∀ g : Tree, sz g = n → probability g x ≤ c) :
    independentProbability n x ≤ c := by
  apply seed_bound
  intro i j hij
  unfold pair
  apply Ele
  intro a ha
  apply Ele
  intro b hb
  have size : sz (fork a b) = n := by rw [sz, ha, hb]; omega
  have bound := h (fork a b) size
  rwa [probability, size] at bound

/-- Polynomial upper tail in the two-draw formulation, with one choice
of constants for all orders n ≥ 2. -/
theorem independent_gap :
    ∃ ε C : ℝ, 0 < ε ∧ 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      independentProbability n ((n : ℝ) ^ (1 - ε)) ≤ C * (n : ℝ) ^ (-ε) := by
  obtain ⟨ε, C, he, hc, bound⟩ := polynomial_gap
  refine ⟨ε, C, he, hc, ?_⟩
  intro n hn
  apply average_host hn
  intro g size
  simpa only [w, size] using bound g (size.symm ▸ hn : 2 ≤ sz g)

end PA
