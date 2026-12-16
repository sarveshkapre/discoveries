import Trace

/-! Invariant for suffixes of an alleged counterexample. Rows are stored
chronologically and the scan visits them from latest to earliest. -/
namespace WitnessDescent.Reverse
open scoped Classical
open Finset
noncomputable section

inductive Good (q : ℤ) (u : ℕ → ℤ) (N s : ℕ) : ℕ → List Cell → Prop where
  | nil : Good q u N s N []
  | cons {t : ℕ} {c : Cell} {cs : List Cell} (ht : t < N)
      (hc : c.credit = credit q u t N) (hf : Fits u s t c.live)
      (rest : Good q u N s (t+1) cs) : Good q u N s t (c::cs)

variable {q : ℤ} {u : ℕ → ℤ} {s t N : ℕ} {cs : List Cell}

lemma shift_credit (b : ℤ) (c : Cell) : (shift b c).credit = c.credit := by
  unfold shift
  cases c.live with
  | none => rfl
  | some a => dsimp only; split <;> rfl

lemma move (hg : Good q u N (s+1) t cs) (hst : s+1 ≤ t) :
    Good q u N s t (cs.map (shift (u (s+1)-u s))) := by
  induction hg with
  | nil => exact .nil
  | @cons i c ds hi hc hf _ ih =>
    exact .cons hi ((shift_credit _ c).trans hc) (shift_fits hst c hf) (ih (by omega))

lemma prepend_up (h : Good q u N (s+1) (s+1) cs) (hs : s < N) (he : u (s+1) = u s + 1) :
    credit q u s N = credit q u (s+1) N + q ∧
    Good q u N s s (up (credit q u s N) cs) := by
  have hm := move h le_rfl
  rw [show u (s+1)-u s = 1 by omega] at hm
  refine ⟨?_, .cons hs rfl ?_ hm⟩
  · rw [credit_step hs,he,show dropAt u s = 0 by simp [dropAt,he]; omega]
    ring
  · change Pending u s s ⟨-1,-1⟩
    exact ⟨he,fun _ hw => hw.1,by simp,by simp [want]⟩

lemma prepend_down (h : Good q u N (s+1) (s+1) cs) (hs : s < N) (he : u (s+1) = u s - 1) :
    credit q u s N = credit q u (s+1) N - q - 1 ∧
    Good q u N s s (down (credit q u s N) cs) := by
  have hm := move h le_rfl
  rw [show u (s+1)-u s = -1 by omega] at hm
  refine ⟨?_, .cons hs rfl ?_ hm⟩
  · rw [credit_step hs,he,show dropAt u s = 1 by simp [dropAt,he]]
    ring
  · change lossAt u s = 0
    simp [lossAt,show u (s+1) ≠ u s + 1 by omega]

end
end WitnessDescent.Reverse
