import Sharing.Path.Entropy
import Sharing.Path.Placements

/-! # The central edge needs three units even after conditioning

The two outside vertices of the four-path can be exposed in succession. Each
exposure costs at least one unit. A final unit comes from recovery by the edge.
-/
namespace Arrival
open Finset
noncomputable section

variable {D : Policy} {L : Graph} {k m : ℕ} {t : ℝ}

/-- A qualified set A contains a private set B that gains access with x.
Conditioning on x removes at least one secret's worth from A, even if W ⊆ B
is already known. -/
theorem Laws.peel (h : Laws D L k t) (A B W : Team) (x : ℕ)
    (ha : A ⊆ range k) (hx : x < k) (hb : B ⊆ A) (hw : W ⊆ B)
    (fresh : x ∉ A) (ok : wins L A) (no : ¬ wins L B) (withx : wins L (insert x B)) :
    H D L (insert x A) - H D L (insert x W) + D.secretEntropy ≤ H D L A - H D L W := by
  have ex : A ∩ insert x B = B := by
    ext i
    simp only [mem_inter,mem_insert]
    exact ⟨fun ⟨hi,u⟩ ↦ u.resolve_left (fun e ↦ fresh (e ▸ hi)),
      fun hi ↦ ⟨hb hi,Or.inr hi⟩⟩
  have st := h.strict A (insert x B) ha
    (insert_subset (mem_range.mpr hx) (hb.trans ha)) ok withx (by rwa [ex])
  rw [ex, union_insert, union_eq_left.mpr hb] at st
  have s := submod D L B (insert x W)
  have ex' : B ∩ insert x W = W := by
    ext i
    simp only [mem_inter,mem_insert]
    exact ⟨fun ⟨hi,u⟩ ↦ u.resolve_left (fun e ↦ fresh (hb (e ▸ hi))),
      fun hi ↦ ⟨hw hi,Or.inr hi⟩⟩
  rw [ex', union_insert, union_eq_left.mpr hw] at s
  linarith only [s, st]

theorem core (h : Laws D (block m) (m+4) t) :
    3 * D.secretEntropy ≤ H D (block m) (insert m (insert (m+1) (range m))) -
      H D (block m) (range m) := by
  let Q := range m
  let A := insert m (insert (m+1) Q)
  have ha : A ⊆ range (m+4) := by
    simp only [A, Q, subset_range, mem_insert, mem_range]; intros; omega
  have a := h.peel A (insert m Q) Q (m+2) ha (by omega)
    (by unfold A; exact insert_subset_insert _ (subset_insert _ _))
    (subset_insert _ _)
    (by simp [A,Q])
    (by simp [block,chain_wins,A,Q])
    (by simp [block,chain_wins,Q])
    (by simp [block,chain_wins,Q])
  have ax : insert (m+2) A ⊆ range (m+4) := insert_subset (by simp) ha
  have b := h.peel (insert (m+2) A) (insert (m+2) (insert (m+1) Q))
    (insert (m+2) Q) (m+3) ax (by omega)
    (insert_subset_insert _ (subset_insert _ _)) (insert_subset_insert _ (subset_insert _ _))
    (by simp [A,Q])
    (by simp [block,chain_wins,A,Q])
    (by simp [block,chain_wins,Q])
    (by simp [block,chain_wins,Q])
  have c := h.growth (insert (m+3) (insert (m+2) Q)) (insert (m+3) (insert (m+2) A))
    (insert_subset (by simp) ax)
    (insert_subset_insert _ (insert_subset_insert _
      ((subset_insert _ _).trans (subset_insert _ _))))
    (by simp [block,chain_wins,Q])
    (by simp [block,chain_wins,A,Q])
  change _ ≤ H D (block m) A - H D (block m) Q
  linarith only [a,b,c]

end
end Arrival
