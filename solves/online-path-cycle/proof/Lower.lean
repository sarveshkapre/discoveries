import Online

/-!
# The three completions in Figure 3

Csirmaz and Tardos' lower bound, in units of the secret entropy.
The lists give zero-based arrival times in position order. In the first two rows
the early pairs AC and AD must overlap. In the last row, CD must still contribute
three units beyond A. Only the addresses of the early shares are identified.
-/

open CsirmazAudit Finset
namespace Seven

/-- Rows 1 and 2. The newcomer at position 2 joins positions 1 and 3. -/
theorem bridge (D : Policy) (p : List ℕ) (good : (run D p).perfect auth)
    (b : ℝ) (cap : ∀ i, (run D p).shareEntropy i ≤ b) :
    H D p {1, 3} + 2 * D.secretEntropy ≤ H D p {1} + 2 * b := by
  have hOverlap := strict D p good {1, 2} {2, 3} (by decide) (by decide) (by decide) (by decide)
  have hGrowth := growth D p good {1, 3} {1, 2, 3} (by decide) (by decide) (by decide)
  have hLeft := sm D p {1} {2}
  have hRight := sm D p {2} {3}
  rw [show ({1, 2} : Finset V) ∪ {2, 3} = {1, 2, 3} by decide,
      show ({1, 2} : Finset V) ∩ {2, 3} = {2} by decide] at hOverlap
  rw [show ({1} : Finset V) ∪ {2} = {1, 2} by decide,
      show ({1} : Finset V) ∩ {2} = ∅ by decide, emp] at hLeft
  rw [show ({2} : Finset V) ∪ {3} = {2, 3} by decide,
      show ({2} : Finset V) ∩ {3} = ∅ by decide, emp] at hRight
  have hMiddle := cap 2
  have hEnd := cap 3
  rw [← single] at hMiddle hEnd
  linarith only [hOverlap, hGrowth, hLeft, hRight, hMiddle, hEnd]

/-- Row 3. In position order A B X C D Y, revealing X and then Y costs two units.
One more remains because AXY cannot recover but CD can. -/
theorem path (D : Policy) (p : List ℕ) (good : (run D p).perfect auth) :
    H D p {0} + 3 * D.secretEntropy ≤ H D p {0, 3, 4} := by
  have hRevealX := strict D p good {0, 3, 4} {0, 2, 3} (by decide) (by decide) (by decide) (by decide)
  have hSplitX := sm D p {0, 3} {0, 2}
  have hRevealY := strict D p good {0, 2, 3, 4} {0, 2, 4, 5} (by decide) (by decide) (by decide) (by decide)
  have hSplitY := sm D p {0, 2, 4} {0, 2, 5}
  have hResidual := growth D p good {0, 2, 5} {0, 2, 3, 4, 5} (by decide) (by decide) (by decide)
  rw [show ({0, 3, 4} : Finset V) ∪ {0, 2, 3} = {0, 2, 3, 4} by decide,
      show ({0, 3, 4} : Finset V) ∩ {0, 2, 3} = {0, 3} by decide] at hRevealX
  rw [show ({0, 3} : Finset V) ∪ {0, 2} = {0, 2, 3} by decide,
      show ({0, 3} : Finset V) ∩ {0, 2} = {0} by decide] at hSplitX
  rw [show ({0, 2, 3, 4} : Finset V) ∪ {0, 2, 4, 5} = {0, 2, 3, 4, 5} by decide,
      show ({0, 2, 3, 4} : Finset V) ∩ {0, 2, 4, 5} = {0, 2, 4} by decide] at hRevealY
  rw [show ({0, 2, 4} : Finset V) ∪ {0, 2, 5} = {0, 2, 4, 5} by decide,
      show ({0, 2, 4} : Finset V) ∩ {0, 2, 5} = {0, 2} by decide] at hSplitY
  linarith only [hRevealX, hSplitX, hRevealY, hSplitY, hResidual]

def mainPath := [0, 1, 4, 2, 3, 5]

def acPath := [1, 0, 4, 2, 3, 5]

def adPath := [1, 0, 4, 3, 2, 5]

/-- Every feasible bound satisfies the inequality, even for nonlinear schemes. -/
theorem lower (t : ℝ) (ht : feasible t) : 7 / 4 ≤ t := by
  obtain ⟨D, hPositive, hRuns⟩ := ht
  obtain ⟨hMain, _⟩ := hRuns mainPath (by unfold valid mainPath; decide)
  obtain ⟨hAC, capAC⟩ := hRuns acPath (by unfold valid acPath; decide)
  obtain ⟨hAD, capAD⟩ := hRuns adPath (by unfold valid adPath; decide)
  have hFirst := bridge D acPath hAC _ capAC
  have hSecond := bridge D adPath hAD _ capAD
  have hThird := path D mainPath hMain
  have hUnion := sm D mainPath {0, 3} {0, 4}
  rw [show ({0, 3} : Finset V) ∪ {0, 4} = {0, 3, 4} by decide,
      show ({0, 3} : Finset V) ∩ {0, 4} = {0} by decide] at hUnion
  -- The late parties can differ. Common addresses identify exactly the early views needed here.
  have same (p r : List ℕ) (A B : Finset V)
      (eq : A.image (fun i => some (addr p i)) = B.image (fun i => some (addr r i))) :
      H D p A = H D r B := by unfold H; rw [eq]
  rw [same acPath mainPath {1, 3} {0, 3} (by decide),
      same acPath mainPath {1} {0} (by decide)] at hFirst
  rw [same adPath mainPath {1, 3} {0, 4} (by decide),
      same adPath mainPath {1} {0} (by decide)] at hSecond
  apply le_of_mul_le_mul_right _ hPositive
  linarith only [hFirst, hSecond, hUnion, hThird]

end Seven
