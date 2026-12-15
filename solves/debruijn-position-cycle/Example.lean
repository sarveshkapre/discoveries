import PositionCycle
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.Perm

/- OEIS A395616, example sigma_2. All digits and all eight transitions
are evaluated inside Lean. This example does not use the C++ code. -/
namespace PositionCycle
def tiny (i : R 3) : R 3 := if i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 6 then 1 else 0

theorem digits (i : R 3) : tiny i = 0 ∨ tiny i = 1 := by
  unfold tiny
  split <;> simp

theorem eight :
    FirstReturn.Trace (fun i => block tiny i 3) (fun x => x = 0) 0 0 [8] := by
  rw [FirstReturn.Trace, FirstReturn.Trace]
  refine ⟨by decide, ?_, by decide +kernel, by simp, by decide +kernel⟩
  intro j hj h8
  interval_cases j <;> decide +kernel

theorem count_pos {n : ℕ} (hn : 0 < n) (w : R n → R n)
    (bits : ∀ i, w i = 0 ∨ w i = 1) (B : R n → Prop) (ho : B 0) (ds : List ℕ)
    (ht : FirstReturn.Trace (fun i => block w i n) B 0 0 ds) (hs : ds.sum = 2^n) :
    0 < Nat.card {p : Equiv.Perm (R n) // admissible p} := by
  obtain ⟨p, _, hp⟩ := of_trace hn w bits B ho ds ht hs
  have : Nonempty {p : Equiv.Perm (R n) // admissible p} := ⟨p, hp⟩
  exact Nat.card_pos

theorem three_pos : 0 < Nat.card {p : Equiv.Perm (R 3) // admissible p} :=
  count_pos (by decide) tiny digits (fun x => x = 0) rfl [8] eight rfl

#print axioms count_pos
#print axioms three_pos
end PositionCycle
