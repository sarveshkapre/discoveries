module

public import Mathlib

@[expose] public section

/-! Coordinate and relabeling conventions for Joseph Van Name's question
https://mathoverflow.net/questions/454973 . Compare the formal problem
statement by Marcus Buffett in Open Math Agents PR 151361. -/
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
