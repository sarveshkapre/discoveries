import BasisPacking
import PrivateLabels
import DualGap
import RankStability

namespace CsirmazAudit

/-- Conditional lower bound on a 175-person structure, starting *before* the
rank-stability estimate. The block ranks and conditional MMRV expression are
explicit hypotheses, as are the usual rank and normalized polymatroid laws. -/
theorem dual_lower_bound (P : Type) [Fintype P] [DecidableEq P] (size : Fintype.card P = 175)
    (r : Finset P → ℕ) (g gs : Finset P → ℝ) (R : ℕ) (δ : ℝ)
    (rz : r ∅ = 0) (gz : g ∅ = 0) (loops : ∀ i, r {i} = 1)
    (rm : Monotone r) (full : r Finset.univ = R)
    (unit : ∀ A i, r (insert i A) = r A ∨ r (insert i A) = r A + 1)
    (dr : ∀ A B i, A ⊆ B → r (insert i B) + r A ≤ r (insert i A) + r B)
    (basis : ∃ B, B.card = R ∧ r B = R)
    (mon : Monotone g) (with_s : ∀ A, g A ≤ gs A)
    (access : ∀ A, gs A = g A + if r A = R then 0 else 1)
    (dg : ∀ A B i, A ⊆ B → g (insert i B) - g B ≤ g (insert i A) - g A)
    (ds : ∀ A B i, A ⊆ B → gs (insert i B) - gs B ≤ gs (insert i A) - gs A)
    (ms : Monotone gs) (share : ∀ A i, g (insert i A) ≤ g A + (1 + δ))
    (blocks : Nat → Finset P) (ranks : ∀ A < 32, (r (blocks A) : ℤ) = table A)
    (w : Fin 5 → ℝ) (offset : ℝ)
    (conditional_mmrv : 0 ≤ mmrv (fun A => g (blocks (31-A)) - offset + blockSum w A)) :
    1 + 1 / 1925 ≤ 1 + δ := by
  apply add_le_add_right
  apply quantitative_gap (fun A => g (blocks A)) w offset δ _ conditional_mmrv
  intro A hA
  have stability := rank_stability_of_rank_axioms r g gs R δ rz gz loops rm full unit dr basis
    mon with_s access dg ds ms share (blocks A)
  rw [size] at stability
  have ht : (r (blocks A) : ℝ) = (table A : ℝ) := by exact_mod_cast ranks A hA
  rw [ht] at stability
  norm_num at stability
  constructor <;> linarith [stability.1, stability.2]

#print axioms dual_lower_bound
end CsirmazAudit
