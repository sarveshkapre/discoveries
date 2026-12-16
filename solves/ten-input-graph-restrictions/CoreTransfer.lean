import Conditional
import Archive136418

namespace NeighborGraphAudit
open PEqualNP.MetaComplexity
open PEqualNP.Outside.Side136418.Library.Helpers.PermInputs

def sideCore (x : Fin 7 → Bool) : Bool :=
  (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 1 && x 6) || (x 2 && x 5) || (x 2 && x 6) || (x 3 && x 5) || (x 4 && x 6) || (x 5 && x 6)

def archiveCore (x : Fin 7 → Bool) : Bool :=
  (x 0 && x 1) || (x 0 && x 2) || (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 2) || (x 1 && x 5) || (x 3 && x 4) || (x 3 && x 6) || (x 5 && x 6)

def sideAugmented (x : Fin 7 → Bool) : Bool :=
  (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 1 && x 6) || (x 2 && x 5) || (x 2 && x 6) || (x 3 && x 5) || (x 3 && x 6) || (x 4 && x 6) || (x 5 && x 6)

def archiveAugmented (x : Fin 7 → Bool) : Bool :=
  (x 0 && x 3) || (x 0 && x 4) || (x 1 && x 4) || (x 1 && x 6) || (x 2 && x 5) || (x 2 && x 6) || (x 3 && x 5) || (x 4 && x 6) || (x 5 && x 6) || (x 3 && x 6)

def sideTarget (x : Fin 10 → Bool) : Bool :=
  (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 6) || (x 2 && x 9) || (x 3 && x 6) || (x 3 && x 7) || (x 4 && x 7) || (x 4 && x 9) || (x 5 && x 8) || (x 5 && x 9) || (x 6 && x 8) || (x 7 && x 9) || (x 8 && x 9)

-- The index map runs from the local core labels to the archived core labels.
def vertexMap (i : Fin 7) : Fin 7 := ([5, 2, 4, 6, 1, 3, 0] : List (Fin 7)).getD i.val 0

theorem relabeledCore : (fun x => sideCore (x ∘ vertexMap)) = archiveCore := by
  funext x
  exact (by decide +kernel : ∀ x, sideCore (x ∘ vertexMap) = archiveCore x) x

theorem sameAugmented : sideAugmented = archiveAugmented := by
  funext x
  exact (by decide +kernel : ∀ x, sideAugmented x = archiveAugmented x) x

theorem fromArchivedCores : ∀ s, HasCircuitSize 10 sideTarget s → 17 ≤ s := by
  apply PEqualNP.Outside.Side136418
  · intro s hs
    change HasCircuitSize 7 sideCore s at hs
    have h := relabel_size vertexMap sideCore s hs
    rw [relabeledCore] at h
    exact PEqualNP.Outside.L_meta_136418.Base0.final s h
  · intro s hs
    change HasCircuitSize 7 sideAugmented s at hs
    rw [sameAugmented] at hs
    exact PEqualNP.Outside.L_meta_136418.Base1.final s hs

#print axioms fromArchivedCores
end NeighborGraphAudit
