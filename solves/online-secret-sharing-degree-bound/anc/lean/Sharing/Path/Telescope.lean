import Sharing.Path.Core

/-! # Add the forced correlations without double counting

The i-th term is a *conditional* mutual information given arrivals 0, ..., i-1.
The pair argument is applied in a different extension for each term. Only the
inequality involving the old shares survives when we return to the main order.
-/
namespace Arrival
open Finset
noncomputable section
variable {D : Policy} {L G : Graph} {m n p r a : ℕ} {t : ℝ}

/-- Conditioning on more participants can only reduce the remaining entropy. -/
theorem diminish (D : Policy) (L : Graph) (i : ℕ) (A B : Team)
    (inc : A ⊆ B) (out : i ∉ B) :
    H D L (insert i B) - H D L B ≤ H D L (insert i A) - H D L A := by
  have s := submod D L B (insert i A)
  have eq : B ∩ insert i A = A := by
    ext j
    simp only [mem_inter,mem_insert]
    exact ⟨fun ⟨hj,u⟩ ↦ u.resolve_left (fun e ↦ out (e ▸ hj)),
      fun hj ↦ ⟨inc hj,Or.inr hj⟩⟩
  rw [eq, union_insert, union_eq_left.mpr inc] at s
  linarith only [s]

/-- In r-p-X-a, the relation between p and a is forced even after conditioning
on the first a arrivals. The unused r may also be outside this graph. -/
theorem bridge (hr : m ≤ p ∧ p < m+2 ∧ m ≤ r ∧ r ≠ m+2 ∧ r ≠ p) (ha : a < m)
    (h : Laws D (chain r p (m+2) a) (m+3) t) :
    H D (chain r p (m+2) a) (insert p (range (a+1))) - H D (chain r p (m+2) a) (range (a+1))
      + 2 * D.secretEntropy ≤
    H D (chain r p (m+2) a) (insert p (range a)) - H D (chain r p (m+2) a) (range a)
      + t * D.secretEntropy := by
  let E := chain r p (m+2) a
  let X := m+2
  let W := range a
  have peel := h.peel (insert p (insert X W)) (insert X W) (insert X W) a
    (by simp only [subset_range,mem_insert,mem_range,X,W]; intros; omega)
    (by omega) (subset_insert _ _) (by exact Subset.rfl)
    (by simp only [mem_insert,mem_range,X,W]; omega)
    (by simp [chain_wins,X]) (by simp only [chain_wins,X,W,mem_insert,mem_range]; omega)
    (by simp [chain_wins,X])
  have recov := h.growth (insert p (insert a W)) (insert X (insert p (insert a W)))
    (by simp only [subset_range,mem_insert,mem_range,X,W]; intros; omega)
    (subset_insert _ _)
    (by simp only [chain_wins,mem_insert,mem_range,W]; omega)
    (by simp [chain_wins,X])
  have dp := diminish D E p W (insert X W) (subset_insert _ _)
    (by simp only [X,W,mem_insert,mem_range]; omega)
  have dx := diminish D E X ∅ (insert a W) (empty_subset _)
    (by simp only [X,W,mem_insert,mem_range]; omega)
  have cap := h.cap X (by unfold X; omega)
  rw [emp, show insert X (∅ : Team) = {X} by simp] at dx
  rw [insert_comm a p, insert_comm a X, insert_comm p X] at peel
  rw [range_add_one]
  change H D E (insert p (insert a W)) - H D E (insert a W) + 2 * D.secretEntropy ≤
    H D E (insert p W) - H D E W + t * D.secretEntropy
  linarith only [peel, recov, dp, dx, cap]

theorem charge (h : achieves D G n t) (fit : Fits G n (block m) (m+4))
    (hr : ends m p r) (ha : a < m) :
    H D (block m) (insert p (range (a+1))) - H D (block m) (range (a+1))
      + 2 * D.secretEntropy ≤
    H D (block m) (insert p (range a)) - H D (block m) (range a) + t * D.secretEntropy := by
  have u := bridge (m:=m) (p:=p) (r:=r) (by unfold ends at hr; omega) ha
    (h.laws (fit.trans (connect hr ha)))
  have e := same_start hr ha
  have lp : p < m+2 := by unfold ends at hr; omega
  have s : range a ⊆ range (m+2) := range_mono (by omega)
  have s' : range (a+1) ⊆ range (m+2) := range_mono (by omega)
  rwa [e.entropy D (insert_subset (mem_range.mpr lp) s'),
    e.entropy D s', e.entropy D (insert_subset (mem_range.mpr lp) s), e.entropy D s] at u

/-- Every additional isolated participant uses another 2−t units of the budget
at the chosen endpoint of the visible edge. -/
theorem telescope (h : achieves D G n t) (fit : Fits G n (block m) (m+4))
    (hr : ends m p r) {j : ℕ} (hj : j ≤ m) :
    H D (block m) (insert p (range j)) - H D (block m) (range j) ≤
      (t - j * (2-t)) * D.secretEntropy := by
  induction j with
  | zero =>
    have cap := (h.laws fit).cap p (by unfold ends at hr; omega)
    simpa [emp] using cap
  | succ i ih =>
    have k := charge h fit hr (by omega : i < m)
    rw [Nat.cast_succ]
    linarith only [k, ih (by omega)]

end
end Arrival
