import Sharing.Star.Demand

/-! # A finite lower bound for a center with indistinguishable old neighbors
-/
namespace StarPrefix
open Finset CsirmazAudit
noncomputable section
variable {P : Type} [DecidableEq P] {D : FiniteScheme P}
  {B U Q L : Finset P} {d : ℕ} {t : ℝ}

def pairs (d : ℕ) := ∑ i ∈ range d, (i:ℝ)

theorem twice_pairs (d : ℕ) : 2*pairs d = (d:ℝ)*(d-1:ℝ) := by
  unfold pairs
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith

theorem Demand.start (h : Demand D B U d t) (size : d ≤ #U) :
    potential D B U d ≤ pairs d * (t*D.secretEntropy) := by
  rw [pairs,sum_mul]
  refine sum_le_sum ?_
  intro i hi
  obtain ⟨L,s,k,eq⟩ := attains D B ((mem_range.mp hi).le.trans size)
  rw [eq]
  refine (total_le D L B).trans ?_
  have v := sum_le_sum (s:=L) fun a ha ↦ (D.increment_cap a B).trans (h.cap a (s ha))
  rwa [sum_const,k,nsmul_eq_mul] at v

theorem Demand.finish (h : Demand D B U d t) (hd : 2 ≤ d) (size : 2*d ≤ #U+2) :
    pairs d * D.secretEntropy ≤ potential D B U d := by
  rw [pairs,sum_mul]
  refine sum_le_sum ?_
  intro i hi
  have hi' := mem_range.mp hi
  obtain ⟨L,s,k,eq⟩ := attains D B (show i ≤ #U by omega)
  rw [eq,← k]
  exact h.still s (by omega)

theorem Demand.steps (h : Demand D B U d t) (hd : 2 ≤ d) {m : ℕ}
    (size : m+2*d ≤ #U+2) :
    pairs d * D.secretEntropy + m*((d:ℝ)-t)*D.secretEntropy ≤ potential D B U d := by
  induction m generalizing B U with
  | zero => simpa using h.finish hd (by omega)
  | succ m ih =>
    obtain ⟨a,ha,paid⟩ := h.decrease (by omega) (by omega)
    have old := ih (h.shift ha) (by rw [card_erase_of_mem ha]; omega)
    rw [Nat.cast_succ]
    linarith only [old,paid]

/-- Claim for M earlier positions and each nonnegative m ≤ M − 2d + 2.
Taking M=d+s corresponds to a star with s isolated participants. -/
theorem Demand.bound (h : Demand D B U d t) (pos : 0 < D.secretEntropy)
    (hd : 2 ≤ d) {m : ℕ} (size : m+2*d ≤ #U+2) :
    (m:ℝ)*((d:ℝ)-t) ≤ pairs d * (t-1) := by
  have z := (h.steps hd size).trans (h.start (by omega))
  apply le_of_mul_le_mul_right _ pos
  linarith only [z]

end
end StarPrefix
