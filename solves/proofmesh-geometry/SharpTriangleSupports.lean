import SmallSupports
import WindowCertificate

/- A row subset carries no implicit simplex, sign or time constraints. -/
namespace ProofMesh.Support
open Spec Algorithm Linear Proof

/-- One row per index, excluding i. -/
def exceptRow (rs : Rows) (i : Nat) :=
  (((List.range rs.length).filter fun j => j != i)).map (entry rs)

abbrev Test := Nat → Fin 7 → Rat

def deletions (rs : Rows) (is : List Nat) (x : Test) (p : Rat → Bool) :=
  is.all fun i => p (x i 6) && assignmentWorks (exceptRow rs i) (x i)

theorem unavoidable (rs : Rows) (is : List Nat) (x : Test) (p : Rat → Bool)
    (ok : deletions rs is x p = true) (s : Finset Nat) (hs : s ⊆ allRows rs)
    (bad : ∀ w : Fin 7 → Rat, p (w 6) = true → Meets rs s (fun k => (w k:ℝ)) → False) :
    is.toFinset ⊆ s := by
  intro i hi
  obtain ⟨hp,hw⟩ := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp ok i (List.mem_toFinset.mp hi))
  by_contra hn
  apply bad (x i) hp
  intro j hj
  apply assignment_satisfies _ _ hw
  have hne : j ≠ i := by rintro rfl; contradiction
  exact List.mem_map.mpr ⟨j,List.mem_filter.mpr
    ⟨List.mem_range.mpr (Finset.mem_range.mp (hs hj)),by simpa using hne⟩,rfl⟩

theorem joint_support (q : Sweep) (a b : Face) (h : CloseDuring q a b) :
    let rs := sweepSystem q a b
    let w := timeWindow q a b
    ∃ u ⊆ allRows rs, u.card ≤ 14 ∧ Lower rs u w.1 ∧ Upper rs u w.2 := by
  obtain ⟨⟨s,hs,sc,lo⟩,⟨t,ht,tc,hi⟩⟩ := window_supports q a b h
  refine ⟨s ∪ t, Finset.union_subset hs ht,
    (Finset.card_union_le s t).trans (Nat.add_le_add sc tc),?_,?_⟩
  · exact fun x hx => lo x fun i h => hx i (Finset.mem_union_left _ h)
  · exact fun x hx => hi x fun i h => hx i (Finset.mem_union_right _ h)

namespace Sharp
def tri : Face := ⟨0,1,2⟩
def panelA : Mesh := ⟨1,#[⟨2,6,6⟩,⟨9,-3,1⟩,⟨7,3,-1⟩],[tri]⟩
def panelB : Mesh := ⟨1,#[⟨11,7,7⟩,⟨3,7,11⟩,⟨1,13,9⟩],[tri]⟩
def along (d : Rat) : Sweep := ⟨panelA,panelB,⟨d,d,d⟩,1⟩
def rows (d : Rat) := sweepSystem (along d) tri tri

def lowerList := [1,2,9,10,12,14,16]
def upperList := [4,5,8,11,13,15,17]
def lowerPoint (t : Rat) : Fin 7 → Rat := ![1,0,0,1/3,1/3,1/3,t]
def upperPoint (t : Rat) : Fin 7 → Rat := ![1/3,1/3,1/3,1,0,0,t]

def lowerTest (t : Rat) : Test
  | 1  => ![301/300,-1/300,0,33/100,1/3,101/300,t]
  | 2  => ![301/300,0,-1/300,33/100,101/300,1/3,t]
  | 9  => ![501/500,0,0,499/1500,1001/3000,1001/3000,t]
  | 10 => ![1,0,0,133/400,533/1600,533/1600,t]
  | 12 => ![1,0,0,101/300,199/600,199/600,t]
  | 14 => ![1,0,0,1/3,197/600,203/600,t]
  | 16 => ![1,0,0,199/600,101/300,199/600,t]
  | _  => lowerPoint (200/199)

def upperTest (t : Rat) : Test
  | 4  => ![33/100,1/3,101/300,301/300,-1/300,0,t]
  | 5  => ![33/100,101/300,1/3,301/300,0,-1/300,t]
  | 8  => ![199/600,799/2400,799/2400,1,0,0,t]
  | 11 => ![899/2700,1801/5400,1801/5400,901/900,0,0,t]
  | 13 => ![199/600,401/1200,401/1200,1,0,0,t]
  | 15 => ![1/3,197/600,203/600,1,0,0,t]
  | 17 => ![101/300,101/300,49/150,1,0,0,t]
  | _  => upperPoint 1

def cert : Bounds := ⟨lowerPoint (1/4), upperPoint (3/4),
  [0,12,12,0,0,0,0,0,0,20,32,0,1,0,1,0,2,0].map (fun r : Rat => r/32),
  [0,0,0,0,12,12,0,0,16,0,0,36,0,2,0,1,0,1].map (fun r : Rat => r/32)⟩

def negative : List Rat := [0,12,12,0,0,0,0,199/25,0,20,32,0,1,0,1,0,2,0]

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

end Sharp
end ProofMesh.Support

#print axioms ProofMesh.Support.unavoidable
#print axioms ProofMesh.Support.joint_support
#print axioms ProofMesh.Support.Sharp.geometry
#print axioms ProofMesh.Support.Sharp.exact_window
#print axioms ProofMesh.Support.Sharp.empty_window
#print axioms ProofMesh.Support.Sharp.first_required
#print axioms ProofMesh.Support.Sharp.last_required
#print axioms ProofMesh.Support.Sharp.fourteen_required
#print axioms ProofMesh.Support.Sharp.eight_required
