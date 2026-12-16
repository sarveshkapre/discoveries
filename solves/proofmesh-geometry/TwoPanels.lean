import WindowCertificate

namespace ProofMesh.Samples
open Spec Algorithm Linear Proof

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def tri : Face := ⟨0,1,2⟩
def panel (x : Int) : Mesh := ⟨1,#[⟨x,0,0⟩,⟨x,1,0⟩,⟨x,0,1⟩],[tri]⟩
def path (e : Rat) : Sweep := ⟨panel 0,panel 1,⟨3,0,0⟩,e⟩
def endpoint (t : Rat) : Fin 7 → Rat := ![1,0,0,1,0,0,t]

def evidence (l h : Rat) : Bounds := ⟨endpoint l,endpoint h,
  [0,0,0,0,0,0,0,0,0,0,1/3,0,1/3,0,0,0,0,0],
  [0,0,0,0,0,0,0,0,0,0,0,1/3,0,1/3,0,0,0,0]⟩

theorem singleton_cert : verifyBounds (path 0) tri tri (evidence (1/3) (1/3)) = true := by
  decide +kernel

theorem interval_cert : verifyBounds (path (1/8)) tri tri (evidence (7/24) (3/8)) = true := by
  decide +kernel

theorem instant (t : ℝ) : ContactAt (path 0) tri tri t ↔ t = 1/3 := by
  rw [bounds_correct _ _ _ _ singleton_cert]
  change ((1/3 : Rat):ℝ) ≤ t ∧ t ≤ ((1/3 : Rat):ℝ) ↔ t = 1/3
  push_cast
  exact ⟨fun h => le_antisymm h.2 h.1,fun h => ⟨h.ge,h.le⟩⟩

theorem interval (t : ℝ) : ContactAt (path (1/8)) tri tri t ↔ 7/24 ≤ t ∧ t ≤ 3/8 := by
  rw [bounds_correct _ _ _ _ interval_cert]
  change ((7/24 : Rat):ℝ) ≤ t ∧ t ≤ ((3/8 : Rat):ℝ) ↔ _
  norm_num

end ProofMesh.Samples

#print axioms ProofMesh.Samples.singleton_cert
#print axioms ProofMesh.Samples.interval_cert
#print axioms ProofMesh.Samples.instant
#print axioms ProofMesh.Samples.interval
