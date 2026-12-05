import Primal
import TableCorrections
import Tightening
import FreeExpansionEntropy

/-! The explicit 175-participant structure has finite perfect schemes
arbitrarily close to unit information ratio. -/
namespace CsirmazAudit.Counterexample175
open Finset

private def removePrivate (h : Finset (Fin 5) → ℕ) (p : Fin 5) (a : ℕ) (S : Finset (Fin 5)) : ℕ :=
  h S - if p ∈ S then a else 0

private abbrev h₁ := removePrivate rawRank 0 18
private abbrev h₂ := removePrivate h₁ 1 24
private abbrev h₃ := removePrivate h₂ 2 24

private theorem tighten_integer {h : Finset (Fin 5) → ℕ} (p : Fin 5) (a : ℕ)
    (good : EntropyApproximable (fun S ↦ (h S : ℝ)))
    (zero : h ∅ = 0)
    (jump : ∀ S, p ∉ S → h S + a ≤ h (insert p S))
    (lower : ∀ S, p ∈ S → a ≤ h S) :
    EntropyApproximable (fun S ↦ (removePrivate h p a S : ℝ)) := by
  have close := good.tighten p (a : ℝ) (Nat.cast_nonneg a) (by exact_mod_cast zero)
    (fun S hs ↦ by exact_mod_cast jump S hs)
  have eq (S : Finset (Fin 5)) :
      (h S : ℝ) - (if p ∈ S then (a : ℝ) else 0) = (removePrivate h p a S : ℝ) := by
    by_cases hs : p ∈ S
    · simp [removePrivate,hs,Nat.cast_sub (lower S hs)]
    · simp [removePrivate,hs]
  simpa only [eq] using close

set_option maxRecDepth 60000 in
set_option maxHeartbeats 0 in
theorem baseRank_entropy : EntropyApproximable (fun S ↦ (baseRank S : ℝ)) := by
  have first : EntropyApproximable (fun S ↦ (h₁ S : ℝ)) :=
    tighten_integer 0 18 rawRank_entropy (by decide) (by decide) (by decide)
  have second : EntropyApproximable (fun S ↦ (h₂ S : ℝ)) :=
    tighten_integer 1 24 first (by decide) (by decide) (by decide)
  have third : EntropyApproximable (fun S ↦ (h₃ S : ℝ)) :=
    tighten_integer 2 24 second (by decide) (by decide) (by decide)
  have h : ∀ S, h₃ S = baseRank S := by decide
  simpa only [h] using third

theorem rank_entropy : FiniteLawRankApproximable rank :=
  (baseRank_entropy.free_expansion baseRank Sigma.fst baseRank_mono).finite_rank rank

theorem primal_certificate (η : ℝ) (hη : 0 < η) :
    ∃ D : FiniteScheme Person, D.perfect (fun S ↦ rank S = 89) ∧
      0 < D.secretEntropy ∧ ∀ p, D.shareEntropy p ≤ (1 + η) * D.secretEntropy :=
  primal_bound rank_entropy η hη

#print axioms rank_entropy
#print axioms primal_certificate
end CsirmazAudit.Counterexample175
