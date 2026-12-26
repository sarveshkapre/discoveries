module

public import Mathlib

@[expose] public section

namespace FanoFiveUpper

/-- A free union of any selected point stars, line stars and earlier paid gates. -/
structure Arm (n : Nat) where
  pointMask : Nat
  lineMask : Nat
  earlier : List (Fin n)

def Arm.eval {R C : Nat} (a : Arm n) (p : Fin R) (l : Fin C) (old : Fin n → Bool) : Bool :=
  a.pointMask.testBit p.val || a.lineMask.testBit l.val || a.earlier.any old

/-- One constructor adds precisely one paid binary intersection. -/
inductive Circuit : Nat → Type where
  | empty : Circuit 0
  | gate : Circuit n → Arm n → Arm n → Circuit (n+1)

def Circuit.eval {R C : Nat} : {n : Nat} → Circuit n → Fin R → Fin C → Fin n → Bool
  | _, .empty, _, _, i => Fin.elim0 i
  | _, .gate prev a b, p, l, i =>
    let old := prev.eval p l
    Fin.lastCases (a.eval p l old && b.eval p l old) old i

end FanoFiveUpper

namespace TriangleOptimality

variable {P L : Type*}

noncomputable def hit (G : P → L → Prop) (p : P) (l : L) : ℤ :=
  @ite _ (G p l) (Classical.propDecidable _) 1 0

/-- Weight of a predicted positive cell, with a penalty for false positives. -/
noncomputable def signedCell (I : P → L → Prop) (p : P) (l : L) :=
  2 * hit I p l - 1

end TriangleOptimality

namespace GainGeometry

open Finset TriangleOptimality
open scoped Classical

variable {P L : Type*}

noncomputable def weight (G Q : P → L → Prop) (p : P) (l : L) : ℤ :=
  if Q p l then signedCell G p l else 0

noncomputable def score (G Q : P → L → Prop) (A : Finset P) (B : Finset L) : ℤ :=
  ∑ p ∈ A, ∑ l ∈ B, weight G Q p l

end GainGeometry

namespace GainRealize

open FanoFiveUpper GainGeometry TriangleOptimality Finset Configuration
open scoped Classical

/-- For order at least three, a three-intersection circuit attains score 10q − 2 without false positives. -/
theorem attained {P L : Type*} [Fintype P] [Fintype L] [Membership P L] [ProjectivePlane P L]
    (hq : 3 ≤ ProjectivePlane.order P L) :
    ∃ (s : Circuit 3) (o : Arm 3),
      let accepts (p : P) (l : L) := o.eval (Fintype.equivFin P p) (Fintype.equivFin L l)
        (s.eval (Fintype.equivFin P p) (Fintype.equivFin L l))
      score (fun p l => p ∈ l) (fun p l => accepts p l = true) univ univ =
        10 * (ProjectivePlane.order P L : ℤ) - 2 ∧ ∀ p l, accepts p l = true → p ∈ l := by
  sorry

end GainRealize

namespace PEqualNP.ThreeGateGain

open FanoFiveUpper GainGeometry TriangleOptimality Finset Configuration

/-- Scores obtainable by ordinary circuits, with arbitrary free unions at the
output and access to all previous intersections. -/
def scores (P L : Type*) [Fintype P] [Fintype L] [Membership P L] : Set ℤ :=
  {v | ∃ (n : Nat) (_ : n ≤ 3) (s : Circuit n) (o : Arm n),
    score (fun p l => p ∈ l) (fun (p : P) (l : L) =>
      o.eval (Fintype.equivFin P p) (Fintype.equivFin L l)
        (s.eval (Fintype.equivFin P p) (Fintype.equivFin L l)) = true) univ univ = v}

/-- For a finite projective plane of order at least sixteen, 10q − 2 is the largest score for at most three paid intersections. -/
theorem exact_maximum {P L : Type*} [Fintype P] [Fintype L] [Membership P L]
    [ProjectivePlane P L] (hq : 16 ≤ ProjectivePlane.order P L) :
    IsGreatest (scores P L) (10 * (ProjectivePlane.order P L : ℤ) - 2) := by
  sorry

end PEqualNP.ThreeGateGain
