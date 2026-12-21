module

public import Mathlib

@[expose] public section

open Finset

/-- Public-facing independent restatement. No mention of compressed systems. -/
def forcesCommon (c k s : ℕ) : Prop :=
  ∀ F : Finset (Finset ℕ), (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    s ≤ (F.filter fun A => k ≤ A.card).card →
    ∃ T ⊆ F, T.card = c ∧ ∃ K : Finset ℕ, k ≤ K.card ∧ ∀ A ∈ T, K ⊆ A

theorem panurge_main :
    (∀ d u : ℕ, 2 ≤ d → u < d → ∃ k₀ : ℕ, ∀ k ≥ k₀,
      IsLeast {s | forcesCommon (2^d+u+1) k s}
        ((∑ i ∈ range (d+1), (k+d).choose i)+u+1)) ∧
    (∀ u : ℕ, u < 2 → ∀ k : ℕ, IsLeast {s | forcesCommon (2^2+u+1) k s}
        ((∑ i ∈ range (2+1), (k+2).choose i)+u+1)) ∧
    (∀ k : ℕ, IsLeast {s | forcesCommon 6 k s} ((k^2+5*k)/2+6)) := by
  sorry
