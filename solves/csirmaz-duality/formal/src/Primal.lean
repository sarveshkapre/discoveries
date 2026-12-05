import Csirmaz175
import PerfectScheme
import HashTypeClass

/-! Public starting points for the finite, exact primal theorem and explicit
rank construction. See the declarations below for the current assumptions. -/

namespace CsirmazAudit.Counterexample175

/-- The primal upper bound for this exact rank function. It remains to
establish the finite-law approximation hypothesis for the published matroid. -/
theorem primal_bound (approx : FiniteLawRankApproximable rank) (η : ℝ) (hη : 0 < η) :
    ∃ D : FiniteScheme Person, D.perfect (fun S ↦ rank S = 89) ∧
      0 < D.secretEntropy ∧ ∀ p, D.shareEntropy p ≤ (1 + η) * D.secretEntropy := by
  apply perfect_rank_scheme rank 89 (by decide) rank_full _ _ approx η hη
  · intro S
    exact (rank_mono (Finset.subset_univ S)).trans_eq rank_full
  · intro i
    exact (rank_atom i).le

end CsirmazAudit.Counterexample175

#print axioms CsirmazAudit.typeclass_hash_entropy
#print axioms CsirmazAudit.empirical_primal
#print axioms CsirmazAudit.rank_primal
#print axioms CsirmazAudit.perfect_rank_scheme
#print axioms CsirmazAudit.rank_approximation_of_laws
#print axioms CsirmazAudit.Counterexample175.rank_full
#print axioms CsirmazAudit.Counterexample175.primal_bound
#print axioms CsirmazAudit.Counterexample175.dual_bound
#print axioms CsirmazAudit.Dealer.independence
#print axioms CsirmazAudit.Dealer.joint_share_entropy
#print axioms MathlibExt.Geometry.Convex.ColorfulCaratheodoryWanted.colorful_caratheodory_finrank
#print axioms MathlibExt.Geometry.Convex.TverbergWanted.tverberg
