module

public import Mathlib

@[expose] public section

namespace Mixing

abbrev Square (d : ℕ) := Fin d × Fin d
variable {d : ℕ}

def Latin (op : Fin d → Fin d → Fin d) :=
  (∀ a b c, op a b = op a c → b = c) ∧
  (∀ b a c, op a b = op c b → a = c)

def first (u : Equiv.Perm (Square d)) := fun a b => (u (a,b)).1
def last (u : Equiv.Perm (Square d)) := fun a b => (u (a,b)).2

def WellMixing (u : Equiv.Perm (Square d)) :=
  Latin (first u) ∧ Latin (last u) ∧ Latin (first u.symm) ∧ Latin (last u.symm)

def orientation (u : Equiv.Perm (Square d)) :=
  u = Equiv.refl _ ∨ u = Equiv.prodComm _ _

def Isotopic (s t : Equiv.Perm (Square d)) :=
  ∃ (a b i j : Equiv.Perm (Fin d)) (before after : Equiv.Perm (Square d)),
    orientation before ∧ orientation after ∧
    s = before.trans ((Equiv.prodCongr i j).trans
      (t.trans ((Equiv.prodCongr a b).trans after)))

end Mixing

namespace WellMixingCounts

open Mixing

def swapIf {X : Type*} (b : Bool) (x : X × X) : X × X :=
  if b then (x.2, x.1) else x

/-- Two pairs of orthogonal Latin squares permit independent symbol relabelings,
    simultaneous transposition, and an exchange of the squares. -/
def trisotopicPairs {X : Type*} (S T : X × X → X × X) : Prop :=
  ∃ (row col first second : Equiv.Perm X) (transpose exchange : Bool),
    ∀ i j, S (i,j) =
      let ij := swapIf transpose (i,j)
      let ab := T (row ij.1, col ij.2)
      swapIf exchange (first ab.1, second ab.2)

/-- The Latin conditions on the two forward coordinates force both inverse coordinates to be Latin. -/
theorem wellMixing_iff {n : ℕ} (T : Equiv.Perm (Square n)) :
    WellMixing T ↔ Latin (fun i j => (T (i, j)).1) ∧
      Latin (fun i j => (T (i, j)).2) := by
  sorry

/-- The coordinate equivalence agrees with independent relabelings, simultaneous transpose and exchange of the squares. -/
theorem isotopic_iff {n : ℕ} (S T : Equiv.Perm (Square n)) :
    Isotopic S T ↔ trisotopicPairs S T := by
  sorry

variable {p : ℕ} [Fact p.Prime]

def slopeMap (r : ZMod p) (u : ZMod p × ZMod p) : ZMod p × ZMod p :=
  (u.1 + u.2, u.1 + r*u.2)

/-- Under those operations two slope maps over a prime field agree up to equivalence precisely when the slopes coincide or have product one. -/
theorem slope_classification (s r : ZMod p) :
    trisotopicPairs (slopeMap s) (slopeMap r) ↔ r = s ∨ s*r = 1 := by
  sorry

def slopePerm (r : ZMod p) (hr : r ≠ 1) : Equiv.Perm (ZMod p × ZMod p) where
  toFun := slopeMap r
  invFun := fun v =>
    let y := (v.2-v.1)/(r-1)
    (v.1-y, y)
  left_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> dsimp [slopeMap] <;> field_simp [sub_ne_zero.mpr hr] <;> ring
  right_inv := by
    rintro ⟨x,y⟩
    apply Prod.ext <;> dsimp [slopeMap] <;> field_simp [sub_ne_zero.mpr hr] <;> ring

def finSlope (r : ZMod p) (hr : r ≠ 1) : Equiv.Perm (Mixing.Square p) :=
  let e := (ZMod.finEquiv p).toEquiv
  ((Equiv.prodCongr e e).trans (slopePerm r hr)).trans (Equiv.prodCongr e.symm e.symm)

/-- Every slope other than zero and one gives a well-mixing permutation in the finite index model. -/
theorem finSlope_mixes (r : ZMod p) (hr : r ≠ 1) (hn : r ≠ 0) :
    Mixing.WellMixing (finSlope r hr) := by
  sorry

/-- In the finite index model the same equality or reciprocal condition classifies this family. -/
theorem finSlope_isotopic (s r : ZMod p) (hs : s ≠ 1) (hr : r ≠ 1) :
    Mixing.Isotopic (finSlope s hs) (finSlope r hr) ↔ r = s ∨ s*r = 1 := by
  sorry

end WellMixingCounts
