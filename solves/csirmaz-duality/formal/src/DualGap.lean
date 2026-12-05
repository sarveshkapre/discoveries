import Mathlib.Tactic

/-! Table 2 and inequality (1) of Csirmaz, DOI 10.1515/jmc-2019-0045.
Five-bit masks use a,b,c,d,e from least to most significant bit.
The last theorem takes the rank-error envelope and conditional MMRV as hypotheses. -/
namespace CsirmazAudit

def table : Nat → Int
  | 0 => 0
  | 1 => 37
  | 2 | 4 => 31
  | 8 | 16 => 38
  | 3 | 5 => 65
  | 9 | 17 => 63
  | 6 => 57
  | 10 | 18 | 12 | 20 => 56
  | 24 => 72
  | 7 => 89
  | 11 | 19 | 13 | 21 => 77
  | 25 | 26 | 28 => 81
  | 14 | 22 => 73
  | _ => 89 -- masks with four or five elements

def info {R : Type} [Add R] [Sub R] (h : Nat → R) (a b c : Nat) : R :=
  h (a ||| c) + h (b ||| c) - h (a ||| b ||| c) - h c

def mmrv {R : Type} [Add R] [Sub R] (h : Nat → R) : R :=
  info h 1 2 4 + info h 2 4 1 + info h 4 1 2 + info h 2 4 8
    + info h 2 4 16 + info h 8 16 0 - info h 2 4 0

theorem complement_violation : mmrv (fun A => table (31 - A)) = -1 := by decide

def blockSum {R : Type} [Add R] [Zero R] (w : Fin 5 → R) (A : Nat) : R :=
  (if A.testBit 0 then w 0 else 0) + (if A.testBit 1 then w 1 else 0) +
  (if A.testBit 2 then w 2 else 0) + (if A.testBit 3 then w 3 else 0) +
  (if A.testBit 4 then w 4 else 0)

theorem dual_table_violation :
    mmrv (fun A => table (31-A) - table 31 +
      blockSum (fun i => table (2^i.val)) A) = -1 := by decide

/-- Taking all 32 possible unions of whole groups recovers Table 2. -/
def outsideWeight (A J : Nat) : Int :=
  blockSum (fun i => table (2^i.val)) (A &&& (31 - J))

theorem factor_identity : ∀ A : Fin 32,
    (∀ J : Fin 32, table A ≤ table J + outsideWeight A J) ∧
      table A = table A + outsideWeight A A := by
  decide

/-- g is evaluated on whole-group unions; offset and w are the constants
from conditioning on the secret and the sums of individual share entropies. -/
theorem quantitative_gap (g : Nat → ℝ) (w : Fin 5 → ℝ) (offset δ : ℝ)
    (approx : ∀ A < 32, (table A : ℝ) ≤ g A ∧ g A ≤ (table A : ℝ) + 175 * δ)
    (conditional_mmrv : 0 ≤ mmrv (fun A => g (31-A) - offset + blockSum w A)) :
    1 / 1925 ≤ δ := by
  simp [mmrv, info, blockSum, Nat.testBit, Nat.reduceOr, Nat.reduceShiftRight] at conditional_mmrv

  have bound (i : Nat) (hi : i < 32) := approx i hi
  -- Positive coefficients use upper bounds, negative ones use lower bounds.
  have pos := And.intro (bound 26 (by decide)).2 (bound 25 (by decide)).2
  have pos' := And.intro (bound 28 (by decide)).2 (bound 21 (by decide)).2
  have pos'' := And.intro (bound 19 (by decide)).2 (bound 13 (by decide)).2
  have pos''' := (bound 11 (by decide)).2
  have neg := And.intro (bound 24 (by decide)).1 (bound 27 (by decide)).1
  have neg' := And.intro (bound 30 (by decide)).1 (bound 29 (by decide)).1
  have neg'' := And.intro (bound 17 (by decide)).1 (bound 9 (by decide)).1
  have neg''' := (bound 7 (by decide)).1
  norm_num [table] at pos pos' pos'' pos''' neg neg' neg'' neg'''
  rcases pos with ⟨_, _⟩
  rcases pos' with ⟨_, _⟩
  rcases pos'' with ⟨_, _⟩
  rcases neg with ⟨_, _⟩
  rcases neg' with ⟨_, _⟩
  rcases neg'' with ⟨_, _⟩
  linarith

#print axioms complement_violation
#print axioms dual_table_violation
#print axioms factor_identity
#print axioms quantitative_gap
end CsirmazAudit
