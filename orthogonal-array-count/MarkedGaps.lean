module
-- Lean module port of https://github.com/sarveshkapre/discoveries/blob/09637739d44317d8a3f5797ea71a13477390cbf6/solves/orthogonal-array-count/MarkedGaps.lean

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Tactic.Ring

@[expose] public section

/- The mark records the end of a run of equal magnitudes. At position
   zero no gap is required. Other marks require a strict drop. -/
namespace StrengthPair

variable {r : ℕ}

def bump (p : Fin (r+1)) (i : Fin r) : ℕ := if i.succ = p then 1 else 0

abbrev Admissible (p : Fin (r+1)) := {z : Fin r → ℕ // ∀ i, i.succ = p → 0 < z i}

def restore (p : Fin (r+1)) (y : Fin r → ℕ) : Admissible p :=
  ⟨fun i => y i + bump p i, fun i h => Nat.lt_of_lt_of_eq (Nat.zero_lt_succ (y i)) (congrArg (Nat.add (y i)) (Eq.symm (show bump p i = 1 from if_pos h)))⟩

def markedGaps (p : Fin (r+1)) : (Fin r → ℕ) ≃ Admissible p where
  toFun := restore p
  invFun z i := z.val i - bump p i
  left_inv y := by funext i; simp [restore]
  right_inv z := by
    apply Subtype.ext
    funext i
    change z.val i - bump p i + bump p i = z.val i
    apply Nat.sub_add_cancel
    by_cases h : i.succ = p
    · simpa [bump,h] using (Nat.succ_le_of_lt (z.property i h))
    · simp [bump,h]

def gapWeight (y : Fin r → ℕ) : ℕ := ∑ i, 2*i.succ.val*y i

theorem bumpWeight (p : Fin (r+1)) : gapWeight (bump p) = 2*p.val := by
  refine Fin.cases ?_ (fun j => ?_) p
  · simp [gapWeight,bump]
  · simp [gapWeight,bump, Finset.sum_ite_eq', mul_ite]

theorem markedWeight (p : Fin (r+1)) (y : Fin r → ℕ) :
    gapWeight ((markedGaps p) y).val = gapWeight y + 2*p.val := by
  rw [← bumpWeight]
  simp [gapWeight,markedGaps,restore,Nat.mul_add,Finset.sum_add_distrib]

#print axioms markedGaps
#print axioms bumpWeight
#print axioms markedWeight

end StrengthPair
