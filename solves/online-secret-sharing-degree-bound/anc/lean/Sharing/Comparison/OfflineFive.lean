import Sharing.Comparison.FiveGroups
import Sharing.Comparison.Offline

/-! # The same five-group family offline
Only the three-unit inequality for one order is needed for the lower bound. -/
namespace OnlineSharing.Five
open CsirmazAudit Finset PairBridge Arrival
noncomputable section

private def fixed {n : ℕ} (D : FiniteScheme (Fin n)) : Hyper.Policy n where
  Outcome := D.Outcome
  finiteOutcome := D.finiteOutcome
  k := D.k
  law := D.law
  secret := D.secret
  Alphabet r := D.Alphabet r.2
  finiteAlphabet r := D.finiteAlphabet r.2
  decidableAlphabet r := D.decidableAlphabet r.2
  share r := D.share r.2

/-- Feasible entropy cap with every role known before sharing. -/
def OfflineCap (m : ℕ) (t : ℝ) : Prop :=
  ∃ D : FiniteScheme (Fin (m+5)), 0 < D.secretEntropy ∧ D.perfect (Hyper.wins (family m)) ∧
    ∀ v, D.shareEntropy v ≤ t * D.secretEntropy

/-- Expanding a vertex into a team leaves the offline optimum at 3/2. -/
theorem offline (m : ℕ) : OfflineCap m (3/2) ∧ ∀ t, OfflineCap m t → 3/2 ≤ t := by
  constructor
  · obtain ⟨D, pos, ok, cap⟩ := Offline.degree (valid m)
    refine ⟨D, pos, ok, ?_⟩
    norm_num at cap
    exact cap
  rintro t ⟨D, pos, ok, cap⟩
  let P := lower (fixed D)
  have exact_law : correct (run P (block m)) (block m) (m+4) :=
    prefix_law (fixed D) (induces m) (by omega) ok
  have h : Laws P (block m) (m+4) t :=
    laws_of_correct exact_law (fun i _ ↦ cap (index (m+5) i))
  have a := diminish P (block m) m ∅ (insert (m+1) (range m)) (empty_subset _) (by simp)
  have b := diminish P (block m) (m+1) ∅ (range m) (empty_subset _) (by simp)
  simp only [emp, insert_empty_eq, sub_zero] at a b
  have p : 0 < P.secretEntropy := pos
  apply le_of_mul_le_mul_right _ p
  linarith only [a, b, core h, h.cap m (by omega), h.cap (m+1) (by omega)]

end
end OnlineSharing.Five
