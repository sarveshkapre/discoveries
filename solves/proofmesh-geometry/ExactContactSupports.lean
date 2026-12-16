import SharpTriangleSupports

/- At tolerance zero the pairs of Cartesian inequalities become equations,
but we still count each of the two orientations as a distinct input row. -/
namespace ProofMesh.Support.Zero
open Spec Algorithm Linear Proof
open Sharp (tri lowerList upperList lowerPoint upperPoint)

def panelA : Mesh := ⟨1,#[⟨2,6,6⟩,⟨15,-9,-5⟩,⟨13,-3,-7⟩],[tri]⟩
def panelB : Mesh := ⟨1,#[⟨16,4,4⟩,⟨-1,7,11⟩,⟨-3,13,9⟩],[tri]⟩
def along (d : Rat) : Sweep := ⟨panelA,panelB,⟨d,d,d⟩,0⟩
def rows (d : Rat) := sweepSystem (along d) tri tri

def lowerTest (t : Rat) : Test
  | 1  => ![601/600,-1/600,0,199/600,1/3,67/200,t]
  | 2  => ![601/600,0,-1/600,199/600,67/200,1/3,t]
  | 9  => ![501/500,0,0,333/1000,667/2000,667/2000,t]
  | 10 => ![1,0,0,1397/4200,2797/8400,2797/8400,t]
  | 12 => ![1,0,0,67/200,133/400,133/400,t]
  | 14 => ![1,0,0,1/3,197/600,203/600,t]
  | 16 => ![1,0,0,133/400,269/800,53/160,t]
  | _  => lowerPoint (200/199)

def upperTest (t : Rat) : Test
  | 4  => ![199/600,1/3,67/200,601/600,-1/600,0,t]
  | 5  => ![199/600,67/200,1/3,601/600,0,-1/600,t]
  | 8  => ![53/160,533/1600,533/1600,1,0,0,t]
  | 11 => ![1997/6000,4003/12000,4003/12000,1001/1000,0,0,t]
  | 13 => ![133/400,267/800,267/800,1,0,0,t]
  | 15 => ![1/3,197/600,203/600,1,0,0,t]
  | 17 => ![67/200,27/80,131/400,1,0,0,t]
  | _  => upperPoint 1

def cert : Bounds := ⟨lowerPoint (1/4), upperPoint (3/4),
  [0,24,24,0,0,0,0,0,0,20,28,0,1,0,1,0,2,0].map (fun r : Rat => r/32),
  [0,0,0,0,24,24,0,0,16,0,0,40,0,2,0,1,0,1].map (fun r : Rat => r/32)⟩

def negative : List Rat := [0,24,24,0,0,0,0,199/25,0,20,28,0,1,0,1,0,2,0]

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem geometry : Nondegenerate panelA ∧ Nondegenerate panelB ∧
    ValidIndices panelA ∧ ValidIndices panelB := by decide +kernel

theorem exact_window (t : ℝ) : ContactAt (along 8) tri tri t ↔ 1/4 ≤ t ∧ t ≤ 3/4 := by
  have ok : verifyBounds (along 8) tri tri cert = true := by decide +kernel
  rw [bounds_correct _ _ _ _ ok]
  change ((1/4 : Rat):ℝ) ≤ t ∧ t ≤ ((3/4 : Rat):ℝ) ↔ _
  norm_num

theorem empty_window : ¬ Feasible (rows (199/100)) := by
  exact contradiction_sound _ negative (by decide +kernel)

theorem first_required (s : Finset Nat) (hs : s ⊆ allRows (rows 8)) (h : Lower (rows 8) s (1/4)) :
    lowerList.toFinset ⊆ s := by
  apply unavoidable (rows 8) lowerList (lowerTest (199/800)) (fun t => decide (t < 1/4))
    (by decide +kernel) s hs
  intro w hp hw
  have lt : (w 6:ℝ) < 1/4 := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr (of_decide_eq_true hp)
  exact (not_lt.mpr (h _ hw)) lt

theorem last_required (s : Finset Nat) (hs : s ⊆ allRows (rows 8)) (h : Upper (rows 8) s (3/4)) :
    upperList.toFinset ⊆ s := by
  apply unavoidable (rows 8) upperList (upperTest (601/800)) (fun t => decide (3/4 < t))
    (by decide +kernel) s hs
  intro w hp hw
  have lt : (3/4:ℝ) < w 6 := by
    simpa using (Rat.cast_lt (K := ℝ)).mpr (of_decide_eq_true hp)
  exact (not_lt.mpr (h _ hw)) lt

theorem fourteen_required (s : Finset Nat) (hs : s ⊆ allRows (rows 8))
    (h : Lower (rows 8) s (1/4)) (g : Upper (rows 8) s (3/4)) : 14 ≤ s.card := by
  have hsub := Finset.union_subset (first_required _ hs h) (last_required _ hs g)
  exact le_trans (by decide +kernel) (Finset.card_le_card hsub)

theorem eight_required (s : Finset Nat) (hs : s ⊆ allRows (rows (199/100)))
    (h : Refutes (rows (199/100)) s) : 8 ≤ s.card := by
  have hsub := unavoidable (rows (199/100)) (7::lowerList) (lowerTest 1) (fun _ => true)
    (by decide +kernel) s hs (fun _ _ hw => h _ hw)
  exact le_trans (by decide +kernel) (Finset.card_le_card hsub)

end Zero
end ProofMesh.Support

#print axioms ProofMesh.Support.Zero.geometry
#print axioms ProofMesh.Support.Zero.exact_window
#print axioms ProofMesh.Support.Zero.empty_window
#print axioms ProofMesh.Support.Zero.first_required
#print axioms ProofMesh.Support.Zero.last_required
#print axioms ProofMesh.Support.Zero.fourteen_required
#print axioms ProofMesh.Support.Zero.eight_required
